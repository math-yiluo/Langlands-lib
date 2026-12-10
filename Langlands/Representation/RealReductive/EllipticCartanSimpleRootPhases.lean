import Langlands.Representation.RealReductive.EllipticCartanRootAlgebra
import Langlands.Representation.RealReductive.EllipticCartanRootCharacter
import Langlands.Representation.RealReductive.EllipticCartanStructure
import Mathlib.LinearAlgebra.QuadraticForm.Dual

/-! # Matching elliptic Cartan root characters by exponentiation -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem finite_cartanRoots (hh : R.IsCartanSubalgebra h) :
    {α : h →ₗ[ℝ] ℂ | R.IsCartanRoot h α}.Finite :=
  (Submodule.finite_ne_bot_of_iSupIndep (R.iSupIndep_cartanRootSpace hh)).subset
    (fun _ hα => hα.2)

private theorem root_im_ne_zero_of_isRegularElement (hh : R.IsEllipticCartan h)
    {X : h} (hX : R.IsRegularElement h X)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) : (α X).im ≠ 0 :=
  fun hz => hX α hα (Complex.ext ((R.isImaginaryCartanRoot_of_isEllipticCartan hh hα).2 X) hz)

private theorem isCartanRoot_neg_of_isEllipticCartan (hh : R.IsEllipticCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) : R.IsCartanRoot h (-α) := by
  obtain ⟨Y, hY, hY0⟩ := (R.cartanRootSpace h α).ne_bot_iff.mp hα.2
  obtain ⟨hZ, hYZ⟩ := R.complexDagger_mem_neg_and_ne_zero
    (R.daggerLie_mem_of_isThetaStableCartan hh.1) hY hY0
  exact ⟨neg_ne_zero.mpr hα.1, (R.cartanRootSpace h (-α)).ne_bot_iff.mpr
    ⟨_, hZ, fun hZ0 => hYZ (by rw [hZ0, map_zero])⟩⟩

private theorem rootPairing_nonpos_of_distinct_simple (hI : R.IsInnerType)
    (hh : R.IsEllipticCartan h) {X : h} (hX : R.IsRegularElement h X)
    {α β : h →ₗ[ℝ] ℂ} (hα : IsSimpleRoot (R.positiveRootsOf h X) α)
    (hβ : IsSimpleRoot (R.positiveRootsOf h X) β) (hne : β ≠ α) :
    R.rootPairing h β α ≤ 0 := by
  by_contra! hpos
  have hd := R.isCartanRoot_sub_of_rootPairing_pos_of_isEllipticCartan
    hI hh hα.1.1 hβ.1.1 hne hpos
  rcases lt_or_gt_of_ne (R.root_im_ne_zero_of_isRegularElement hh hX hd) with hn | hp
  · have hneg : -(β - α) ∈ R.positiveRootsOf h X :=
      ⟨R.isCartanRoot_neg_of_isEllipticCartan hh hd, by
        simpa only [LinearMap.neg_apply, Complex.neg_im, neg_pos] using hn⟩
    exact hα.2 β hβ.1 _ hneg (by abel)
  · exact hβ.2 α hα.1 (β - α) ⟨hd, hp⟩ (by abel)

private theorem exists_simpleRoot_im_values (hI : R.IsInnerType) (hh : R.IsEllipticCartan h)
    {X : h} (hX : R.IsRegularElement h X)
    (a : {α // IsSimpleRoot (R.positiveRootsOf h X) α} → ℝ) :
    ∃ Y : R.cartanZeroLieAlgebra h, ∀ α, (α.val (R.cartanZeroToCartan h Y)).im = a α := by
  classical
  let c := h ⊓ R.realKAlgebra
  let toCartan : c →ₗ[ℝ] h := (LieSubalgebra.inclusion inf_le_left).toLinearMap
  let B : LinearMap.BilinForm ℝ c := R.negTraceFormDual c
  let H (α : {α // IsSimpleRoot (R.positiveRootsOf h X) α}) : c :=
    ⟨R.corootVector h α.val, (R.corootVector h α.val).property,
      R.mem_realKAlgebra_of_mem_lieZeroGroup hI hh (R.corootVector h α.val).property
        (R.corootVector_mem_lieZeroGroup hh.1.1 α.property.1.1)⟩
  have hDual (α : {α // IsSimpleRoot (R.positiveRootsOf h X) α}) :
      R.IsCorootVector h α.val (toCartan (H α)) :=
    R.isCorootVector_corootVector h
      (R.exists_corootVector_of_isCartanSubalgebra h hh.1.1 α.val)
  let f : Module.Dual ℝ c := (R.negTraceFormDual h).flip X ∘ₗ toCartan
  have hB : B.toQuadraticMap.PosDef := fun Y hY =>
    R.neg_traceForm_self_pos Y.property.2 (fun hz => hY (Subtype.ext hz))
  have hIndep : LinearIndependent ℝ H := by
    refine B.linearIndependent_of_pairwise_le_zero hB f H (fun α => ?_) (fun α β hne => ?_)
    · change 0 < -traceForm _ _
      rw [hDual α X]
      exact α.property.1.2
    · change -traceForm _ _ ≤ 0
      rw [traceForm_comm]
      change -traceForm ((toCartan (H β) : R.lieAlgebra) : A)
        ((toCartan (H α) : R.lieAlgebra) : A) ≤ 0
      rw [hDual β (toCartan (H α))]
      exact R.rootPairing_nonpos_of_distinct_simple hI hh hX α.property β.property
        (fun he => hne (Subtype.ext he.symm))
  let b := Module.Basis.span hIndep
  obtain ⟨g, hg⟩ := (b.constr ℝ a).exists_extend
  obtain ⟨Z, hZ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp (R.negTraceFormDual_injective (𝔟 := c) inf_le_right) g
  obtain ⟨Y, hY⟩ := R.exists_cartanZeroToCartan_eq (Y := toCartan Z)
    (R.realKAlgebra_le_lieZeroGroup Z.property.2)
  refine ⟨Y, fun α => ?_⟩
  have hgα : g (H α) = a α := by
    have he := LinearMap.congr_fun hg (b α)
    rw [Module.Basis.constr_basis] at he
    change g (↑(b α)) = a α at he
    simpa only [b, Module.Basis.coe_span_apply] using he
  rw [hY, ← hDual α (toCartan Z)]
  change B (H α) Z = a α
  calc
    B (H α) Z = B Z (H α) := by
      simp only [B, negTraceFormDual_apply]
      rw [traceForm_comm]
    _ = a α := (LinearMap.congr_fun hZ (H α)).trans hgα

/-- The homomorphism collecting the values of all root characters on the Cartan subgroup. -/
def cartanRootCharacterFamily :
    R.cartanSubgroup h →* ({α : h →ₗ[ℝ] ℂ // R.IsCartanRoot h α} → ℂˣ) :=
  MonoidHom.pi fun α => R.cartanRootCharacter h α.val

/-- Every element of an elliptic Cartan subgroup has the same root-character values as a
Cartan exponential. -/
theorem exists_cartanZeroExp_rootCharacter_eq (hR : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (hh : R.IsEllipticCartan h) (g : R.cartanSubgroup h) :
    ∃ Y : R.cartanZeroLieAlgebra h,
      R.cartanRootCharacterFamily (R.cartanZeroExpToSubgroup hR hh.1.1 Y) =
        R.cartanRootCharacterFamily g := by
  classical
  let Roots := {α : h →ₗ[ℝ] ℂ // R.IsCartanRoot h α}
  have hFinite := R.finite_cartanRoots hh.1.1
  let : Finite Roots := hFinite.to_subtype
  let imRoot (α : Roots) : Module.Dual ℝ h := Complex.imLm ∘ₗ α.val
  have him (α : Roots) : ∃ X, imRoot α X ≠ 0 := by
    by_contra! hzero
    exact α.property.1 (LinearMap.ext fun X =>
      Complex.ext ((R.isImaginaryCartanRoot_of_isEllipticCartan hh α.property).2 X) (hzero X))
  obtain ⟨X, hX⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists imRoot him
  have hReg : R.IsRegularElement h X := fun α hα hz =>
    hX ⟨α, hα⟩ (by simp [imRoot, hz])
  let P := R.positiveRootsOf h X
  obtain ⟨Y, hY⟩ := R.exists_simpleRoot_im_values hI hh hReg
    (fun α => Complex.arg (R.cartanRootCharacter h α.val g : ℂ))
  let e := R.cartanZeroExpToSubgroup hR hh.1.1 Y
  let : CompactSpace (R.cartanSubgroup h) := R.compactSpace_cartanSubgroup_of_isEllipticCartan hI hh
  have hSimple (α : h →ₗ[ℝ] ℂ) (hα : IsSimpleRoot P α) :
      R.cartanRootCharacter h α e = R.cartanRootCharacter h α g := by
    apply Units.ext
    rw [R.cartanRootCharacter_cartanZeroExp hR hh.1 hα.1.1]
    have hRe := (R.isImaginaryCartanRoot_of_isEllipticCartan hh hα.1.1).2
      (R.cartanZeroToCartan h Y)
    have hIm := hY ⟨α, hα⟩
    have hαY : α (R.cartanZeroToCartan h Y) =
        (Complex.arg (R.cartanRootCharacter h α g : ℂ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hRe, hIm]
    rw [hαY]
    simpa only [R.norm_cartanRootCharacter_eq_one, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (R.cartanRootCharacter h α g : ℂ)
  let S := (hFinite.subset (show P ⊆ {α | R.IsCartanRoot h α} from fun _ hα => hα.1)).toFinset
  have hS (α : h →ₗ[ℝ] ℂ) : α ∈ S ↔ α ∈ P := Set.Finite.mem_toFinset _
  let height (α : h →ₗ[ℝ] ℂ) := (S.filter fun β => (β X).im < (α X).im).card
  have hlt {α β : h →ₗ[ℝ] ℂ} (hβ : β ∈ P) (h : (β X).im < (α X).im) :
      height β < height α := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun γ hγ => ?_).2
      ⟨β, Finset.mem_filter.mpr ⟨(hS β).mpr hβ, h⟩, fun hh => (Finset.mem_filter.mp hh).2.false⟩)
    obtain ⟨hγ, hγlt⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨hγ, hγlt.trans h⟩
  have hPos (α : h →ₗ[ℝ] ℂ) (hα : α ∈ P) :
      R.cartanRootCharacter h α e = R.cartanRootCharacter h α g := by
    suffices hn : ∀ n : ℕ, ∀ β ∈ P, height β = n →
        R.cartanRootCharacter h β e = R.cartanRootCharacter h β g from hn _ α hα rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro β hβ hheight
      by_cases hs : IsSimpleRoot P β
      · exact hSimple β hs
      · obtain ⟨γ, hγ, δ, hδ, rfl⟩ : ∃ γ ∈ P, ∃ δ ∈ P, β = γ + δ := by
          by_contra! hn
          exact hs ⟨hβ, hn⟩
        have hγlt : height γ < n := hheight ▸ hlt hγ (by
          simpa only [LinearMap.add_apply, Complex.add_im] using
            lt_add_of_pos_right (γ X).im hδ.2)
        have hδlt : height δ < n := hheight ▸ hlt hδ (by
          simpa only [LinearMap.add_apply, Complex.add_im] using
            lt_add_of_pos_left (δ X).im hγ.2)
        rw [R.cartanRootCharacter_add_of_isEllipticCartan hI hh hγ.1 hδ.1 hβ.1,
          R.cartanRootCharacter_add_of_isEllipticCartan hI hh hγ.1 hδ.1 hβ.1,
          ih _ hγlt γ hγ rfl, ih _ hδlt δ hδ rfl]
  refine ⟨Y, ?_⟩
  funext ⟨α, hα⟩
  change R.cartanRootCharacter h α e = R.cartanRootCharacter h α g
  rcases lt_or_gt_of_ne (R.root_im_ne_zero_of_isRegularElement hh hReg hα) with hn | hp
  · have hneg : -α ∈ P := ⟨R.isCartanRoot_neg_of_isEllipticCartan hh hα,
      by simpa only [LinearMap.neg_apply, Complex.neg_im, neg_pos] using hn⟩
    simpa only [cartanRootCharacter_neg (R.daggerLie_mem_of_isThetaStableCartan hh.1), inv_inj]
      using hPos (-α) hneg
  · exact hPos α ⟨hα, hp⟩

end Langlands.RealReductive.RealReductiveGroup
