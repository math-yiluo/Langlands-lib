import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Mathlib.Algebra.Module.Submodule.Union

/-! # Positive systems for parameters on a compact Cartan -/

noncomputable section

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}

private theorem compactCartanRoot_im_ne_zero (ht : R.IsCompactCartan t)
    {α : t →ₗ[ℝ] ℂ} (hα : R.IsRoot t α) {X : t} (hX : α X ≠ 0) : (α X).im ≠ 0 := by
  intro he
  exact hX (Complex.ext ((compactCartanRootNegation R t ht α hα).1 X) he)

/-- Every form on a compact Cartan is dominant for the positive roots of some regular element. -/
theorem exists_isDominant_positiveRootsOf (ht : R.IsCompactCartan t)
    (lam : t →ₗ[ℝ] ℂ) :
    ∃ X : t, R.IsRegularElement t X ∧ R.IsDominant t (R.positiveRootsOf t X) lam := by
  classical
  let Roots := {α : t →ₗ[ℝ] ℂ // R.IsRoot t α}
  let : Finite Roots :=
    (compactCartanCharacterData R t ht).2.2.1.to_subtype
  let imRoot (α : Roots) : Module.Dual ℝ t := Complex.imLm.comp α.val
  have hne (α : Roots) : ∃ Y, imRoot α Y ≠ 0 := by
    by_contra! hzero
    apply α.property.1
    apply LinearMap.ext
    intro Y
    exact Complex.ext ((compactCartanRootNegation R t ht α α.property).1 Y) (hzero Y)
  obtain ⟨Y, hY⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists imRoot hne
  let X := R.corootVector t lam
  let f (α : Roots) (s : ℝ) : ℝ := imRoot α X + s * imRoot α Y
  have hsigned : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ α : Roots,
      (imRoot α X < 0 → f α s < 0) ∧ (0 < imRoot α X → 0 < f α s) := by
    refine Filter.eventually_all.mpr fun α => ?_
    have hc : Continuous (f α) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hzero : f α 0 = imRoot α X := by simp [f]
    have hn : ∀ᶠ s in 𝓝 (0 : ℝ), imRoot α X < 0 → f α s < 0 := by
      by_cases h : imRoot α X < 0
      · have ho : (f α) ⁻¹' Iio (0 : ℝ) ∈ 𝓝 (0 : ℝ) :=
          (isOpen_Iio.preimage hc).mem_nhds (show f α 0 < 0 by rwa [hzero])
        exact Filter.Eventually.mono ho fun _ hs _ => hs
      · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
    have hp : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < imRoot α X → 0 < f α s := by
      by_cases h : 0 < imRoot α X
      · have ho : (f α) ⁻¹' Ioi (0 : ℝ) ∈ 𝓝 (0 : ℝ) :=
          (isOpen_Ioi.preimage hc).mem_nhds (show 0 < f α 0 by rwa [hzero])
        exact Filter.Eventually.mono ho fun _ hs _ => hs
      · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
    exact hn.and hp
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  obtain ⟨s, hs, hsign⟩ := (hpos.and (hsigned.filter_mono nhdsWithin_le_nhds)).exists
  have he (α : Roots) : (α.val (X + s • Y)).im = f α s := by
    change imRoot α (X + s • Y) = f α s
    rw [map_add, map_smul]
    rfl
  refine ⟨X + s • Y, ?_, ?_⟩
  · intro α hα
    let a : Roots := ⟨α, hα⟩
    have hf : f a s ≠ 0 := by
      rcases lt_trichotomy (imRoot a X) 0 with hn | hz | hp
      · exact ((hsign a).1 hn).ne
      · change imRoot a X + s * imRoot a Y ≠ 0
        rw [hz, zero_add]
        exact mul_ne_zero (ne_of_gt hs) (hY a)
      · exact ((hsign a).2 hp).ne'
    intro hz
    exact hf ((he a).symm.trans (by simp [a, hz]))
  · intro α hα
    have ha : R.IsRoot t α ∧ 0 < (α (X + s • Y)).im := hα
    rw [R.rootPairing_eq_im_apply_corootVector t ht.1]
    exact le_of_not_gt fun hn =>
      ((hsign ⟨α, ha.1⟩).1 hn).not_gt ((he ⟨α, ha.1⟩) ▸ ha.2)

/-- The finite set of roots of a compact Cartan whose value at `X` has positive imaginary part. -/
def compactCartanPositiveFinset (ht : R.IsCompactCartan t) (X : t) : Finset (t →ₗ[ℝ] ℂ) :=
  ((compactCartanCharacterData R t ht).2.2.1.subset
    (show R.positiveRootsOf t X ⊆ {α | R.IsRoot t α} from fun _ ha => ha.1)).toFinset

@[simp]
theorem coe_compactCartanPositiveFinset (ht : R.IsCompactCartan t) (X : t) :
    (R.compactCartanPositiveFinset ht X : Set (t →ₗ[ℝ] ℂ)) = R.positiveRootsOf t X :=
  Set.Finite.coe_toFinset _

/-- A regular element gives a finite positive system in the partition-and-addition formulation. -/
theorem isCartanPositiveSystem_compactCartanPositiveFinset (ht : R.IsCompactCartan t)
    {X : t} (hX : R.IsRegularElement t X) :
    R.IsCartanPositiveSystem t (R.compactCartanPositiveFinset ht X) := by
  have hm (α : t →ₗ[ℝ] ℂ) :
      α ∈ R.compactCartanPositiveFinset ht X ↔ R.IsRoot t α ∧ 0 < (α X).im := by
    change α ∈ (R.compactCartanPositiveFinset ht X : Set (t →ₗ[ℝ] ℂ)) ↔ _
    rw [R.coe_compactCartanPositiveFinset ht]
    rfl
  refine ⟨fun α => ?_, fun α ha => ?_, fun α ha β hb hab => ?_⟩
  · rw [hm, hm]
    constructor
    · intro hα
      rcases lt_or_gt_of_ne (R.compactCartanRoot_im_ne_zero ht hα (hX α hα)) with hn | hp
      · right
        exact ⟨(compactCartanRootNegation R t ht α hα).2,
          by simpa only [LinearMap.neg_apply, Complex.neg_im] using neg_pos.mpr hn⟩
      · exact Or.inl ⟨hα, hp⟩
    · rintro (ha | ha)
      · exact ha.1
      · change R.IsRoot t α
        simpa only [neg_neg] using (compactCartanRootNegation R t ht (-α) ha.1).2
  · rw [hm] at ha ⊢
    simp only [LinearMap.neg_apply, Complex.neg_im, neg_pos]
    exact fun hb => ha.2.not_gt hb.2
  · rw [hm] at ha hb ⊢
    exact ⟨hab, by
      rw [LinearMap.add_apply, Complex.add_im]
      exact add_pos ha.2 hb.2⟩

/-- The set and finite-set definitions use the same half sum. -/
theorem rho_coe_finset_eq_rhoFunctional (t : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (t →ₗ[ℝ] ℂ)) : rho (P : Set (t →ₗ[ℝ] ℂ)) = R.rhoFunctional t P := by
  have hsum : (∑ᶠ α ∈ (P : Set (t →ₗ[ℝ] ℂ)), α) = ∑ α ∈ P, α :=
    finsum_mem_finset_eq_sum (fun α => α) P
  rw [rho, rhoFunctional, hsum]
  apply LinearMap.ext
  intro X
  simp only [LinearMap.smul_apply, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, smul_eq_mul]

end Langlands.RealReductive.RealReductiveGroup
