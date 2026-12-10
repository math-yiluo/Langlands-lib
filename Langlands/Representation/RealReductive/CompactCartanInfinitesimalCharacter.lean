import Langlands.Algebra.HarishChandra.HighestWeightVerma
import Langlands.Algebra.LieCentralRadicalBaseChange
import Langlands.Representation.RealReductive.CartanRootDecomposition
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeTransport
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Flat.Basic

/-! # Infinitesimal characters of compact Cartan parameters -/

noncomputable section

open LieModule Langlands.Algebra.HarishChandra
open scoped TensorProduct

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private def complexCartanMap (𝔱 : LieSubalgebra ℝ R.lieAlgebra) :
    ℂ ⊗[ℝ] 𝔱 →ₗ⁅ℂ⁆ R.complexLieAlgebra :=
  Langlands.Algebra.LieCentralRadical.baseChangeHom (K := ℂ) 𝔱.incl

/-- The complexification of a real Cartan, as a Lie subalgebra of the complexified Lie algebra. -/
def complexCartanSubalgebra (𝔱 : LieSubalgebra ℝ R.lieAlgebra) :
    LieSubalgebra ℂ R.complexLieAlgebra :=
  (R.complexCartanMap 𝔱).range

private def complexCartanEquiv (𝔱 : LieSubalgebra ℝ R.lieAlgebra) :
    ℂ ⊗[ℝ] 𝔱 ≃ₗ⁅ℂ⁆ R.complexCartanSubalgebra 𝔱 :=
  LieEquiv.ofInjective (R.complexCartanMap 𝔱) <|
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) 𝔱.toSubmodule.subtype
      Subtype.val_injective

local notation "H" => R.complexCartanSubalgebra 𝔱

/-- The image of `X` in the complexified Cartan. -/
def complexCartanOne (X : 𝔱) : H :=
  R.complexCartanEquiv 𝔱 ((1 : ℂ) ⊗ₜ[ℝ] X)

/-- The complex-linear extension of a complex-valued form on the real Cartan. -/
def complexCartanForm (α : 𝔱 →ₗ[ℝ] ℂ) : H →ₗ[ℂ] ℂ :=
  α.liftBaseChange ℂ ∘ₗ (R.complexCartanEquiv 𝔱).symm.toLinearEquiv.toLinearMap

theorem coe_complexCartanOne (X : 𝔱) :
    (R.complexCartanOne X : R.complexLieAlgebra) = (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra) :=
  rfl

theorem complexCartanForm_one (α : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱) :
    R.complexCartanForm α (R.complexCartanOne X) = α X := by
  simp [complexCartanForm, complexCartanOne]

/-- Complex-linear maps on the complex Cartan agree if they agree on the real Cartan. -/
theorem complexCartan_ext {V : Type*} [AddCommGroup V] [Module ℂ V] {f g : H →ₗ[ℂ] V}
    (h : ∀ X : 𝔱, f (R.complexCartanOne X) = g (R.complexCartanOne X)) : f = g := by
  let e := (R.complexCartanEquiv 𝔱).toLinearEquiv
  have he : f.comp e.toLinearMap = g.comp e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z Z
    rw [show z ⊗ₜ[ℝ] Z = z • ((1 : ℂ) ⊗ₜ[ℝ] Z) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    simp only [map_smul]
    exact congrArg (z • ·) (h Z)
  apply LinearMap.ext
  intro Y
  obtain ⟨y, rfl⟩ := e.surjective Y
  exact LinearMap.congr_fun he y

private theorem complexCartanForm_injective :
    Function.Injective (R.complexCartanForm (𝔱 := 𝔱)) := by
  intro α β h
  ext X
  simpa only [R.complexCartanForm_one] using
    LinearMap.congr_fun h (R.complexCartanOne X)

private theorem lie_eq_complexCartanForm {α : 𝔱 →ₗ[ℝ] ℂ}
    {Y : R.complexLieAlgebra} (hY : Y ∈ R.cartanRootSpace 𝔱 α) (h : H) :
    ⁅(h : R.complexLieAlgebra), Y⁆ = R.complexCartanForm α h • Y := by
  obtain ⟨x, rfl⟩ := (R.complexCartanEquiv 𝔱).surjective h
  have hform : R.complexCartanForm α (R.complexCartanEquiv 𝔱 x) = α.liftBaseChange ℂ x := by
    simp [complexCartanForm]
  change ⁅R.complexCartanMap 𝔱 x, Y⁆ = R.complexCartanForm α (R.complexCartanEquiv 𝔱 x) • Y
  rw [hform]
  clear hform
  induction x using TensorProduct.inductionOn with
  | tmul c X =>
      change ⁅c ⊗ₜ[ℝ] (X : R.lieAlgebra), Y⁆ = (c • α X) • Y
      have hc : c ⊗ₜ[ℝ] (X : R.lieAlgebra) = c • ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, smul_lie (R := ℂ) c ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) Y, smul_assoc,
        (R.mem_cartanRootSpace 𝔱).mp hY X]
  | add x x' hx hx' => rw [map_add, add_lie, hx, hx', map_add, add_smul]

private theorem mem_complexCartanSubalgebra_of_zeroRoot (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {Y : R.complexLieAlgebra} (hY : Y ∈ R.cartanRootSpace 𝔱 0) : Y ∈ H := by
  obtain ⟨X₁, X₂, rfl⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace h𝔱 hY
  exact ⟨(1 : ℂ) ⊗ₜ[ℝ] X₁ + Complex.I ⊗ₜ[ℝ] X₂, map_add _ _ _⟩

theorem isLieAbelian_complexCartan (h𝔱 : R.IsCartanSubalgebra 𝔱) : IsLieAbelian H := by
  let : IsLieAbelian 𝔱 := R.isLieAbelian_of_isCartanSubalgebra h𝔱
  constructor
  intro x y
  apply Subtype.ext
  change ⁅(x : R.complexLieAlgebra), (y : R.complexLieAlgebra)⁆ = 0
  apply (R.lie_eq_complexCartanForm (α := 0) ?_ x).trans
    (by simp [complexCartanForm])
  apply (R.mem_cartanRootSpace 𝔱).mpr
  intro Y
  rw [LinearMap.zero_apply, zero_smul]
  obtain ⟨z, hz⟩ := y.property
  change R.complexCartanMap 𝔱 z = (y : R.complexLieAlgebra) at hz
  rw [← hz]
  change ⁅R.complexCartanMap 𝔱 ((1 : ℂ) ⊗ₜ[ℝ] Y), R.complexCartanMap 𝔱 z⁆ = 0
  rw [← LieHom.map_lie]
  suffices ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, z⁆ = 0 by rw [this, map_zero]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul c Z => rw [LieAlgebra.ExtendScalars.bracket_tmul, trivial_lie_zero 𝔱 𝔱, TensorProduct.tmul_zero]
  | add z z' hz hz' => rw [lie_add ((1 : ℂ) ⊗ₜ[ℝ] Y) z z', hz, hz', add_zero]

/-- A Cartan root-space basis ordered by a regular chamber element, with every root represented. -/
theorem exists_sortedWeightBasis (h𝔱 : R.IsCompactCartan 𝔱)
    (X₀ : 𝔱) (hX₀ : R.IsRegularElement 𝔱 X₀) :
    ∃ (S : SortedWeightBasis H (-Complex.I • R.complexCartanOne X₀))
      (α : Fin S.n → 𝔱 →ₗ[ℝ] ℂ),
      (∀ i, S.w i = R.complexCartanForm (α i)) ∧
      (∀ i, S.b i ∈ R.cartanRootSpace 𝔱 (α i)) ∧
      ∀ β, R.IsRoot 𝔱 β → ∃ i, α i = β := by
  classical
  let W := R.cartanRootSpace 𝔱
  have hInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (R.iSupIndep_cartanRootSpace h𝔱.1) (R.iSup_cartanRootSpace_eq_top h𝔱.1)
  let bases (α : 𝔱 →ₗ[ℝ] ℂ) := Module.finBasis ℂ (W α)
  let c := hInternal.collectedBasis bases
  let J := Σ α : 𝔱 →ₗ[ℝ] ℂ, Fin (Module.finrank ℂ (W α))
  let _ : Finite J := Module.Finite.finite_basis c
  let _ : Fintype J := Fintype.ofFinite J
  let n := Fintype.card J
  let e : Fin n ≃ J := (Fintype.equivFin J).symm
  let val (i : Fin n) := -((e i).1 X₀).im
  let f : Fin n ≃ J := (Tuple.sort val).trans e
  let b := c.reindex f.symm
  let wt (i : Fin n) := R.complexCartanForm (f i).1
  have hm (i : Fin n) : b i ∈ W (f i).1 := by
    have hb : b i = c (f i) := by simp [b]
    rw [hb]
    exact hInternal.collectedBasis_mem bases (f i)
  have hne (i : Fin n) : W (f i).1 ≠ ⊥ := fun h =>
    b.ne_zero i (by simpa [h] using hm i)
  have he (i : Fin n) : (wt i (-Complex.I • R.complexCartanOne X₀)).re = ((f i).1 X₀).im := by
    simp [wt, map_smul, R.complexCartanForm_one, Complex.mul_re]
  refine ⟨⟨n, b, fun i => wt i, ?_, ?_, ?_, ?_⟩, fun i => (f i).1, fun _ => rfl, hm, ?_⟩
  · intro i
    exact (mem_weightSpace _ _).mpr (R.lie_eq_complexCartanForm (hm i))
  · intro i j hij
    change (wt j (-Complex.I • R.complexCartanOne X₀)).re ≤
      (wt i (-Complex.I • R.complexCartanOne X₀)).re
    rw [he, he]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort val hij)
  · intro i hi
    change (wt i (-Complex.I • R.complexCartanOne X₀)).re = 0 at hi
    rw [he] at hi
    have hα : (f i).1 = 0 := by
      by_contra hα
      have hroot : R.IsRoot 𝔱 (f i).1 := ⟨hα, hne i⟩
      apply hX₀ _ hroot
      exact Complex.ext ((compactCartanRootNegation R 𝔱 h𝔱 _ hroot).1 X₀) hi
    refine ⟨R.mem_complexCartanSubalgebra_of_zeroRoot h𝔱.1 (hα ▸ hm i), ?_⟩
    simp [wt, hα, complexCartanForm]
  · intro i j hi hij
    have hα : (f i).1 ≠ 0 := by
      intro h
      exact hi (by simp [wt, h, complexCartanForm])
    have hEq : (f i).1 = (f j).1 := R.complexCartanForm_injective
      (LinearMap.ext fun x => congrFun hij x)
    have hdim := R.finrank_cartanRootSpace_eq_one h𝔱.isThetaStableCartan ⟨hα, hne i⟩
    apply f.injective
    change Module.finrank ℂ (W (f i).1) = 1 at hdim
    generalize hi' : f i = a at hEq hdim ⊢
    generalize hj' : f j = d at hEq ⊢
    rcases a with ⟨α, k⟩
    rcases d with ⟨β, l⟩
    change α = β at hEq
    subst β
    congr 1
    change Module.finrank ℂ (W α) = 1 at hdim
    exact Fin.ext (by omega)
  · intro β hβ
    have hdim := R.finrank_cartanRootSpace_eq_one h𝔱.isThetaStableCartan hβ
    let j : J := ⟨β, ⟨0, by simp [W, hdim]⟩⟩
    refine ⟨f.symm j, ?_⟩
    change (f (f.symm j)).1 = β
    rw [f.apply_symm_apply]

/-- Every form on a compact Cartan has an infinitesimal character in the
highest-weight sense at the chosen positive system. -/
theorem exists_infinitesimalCharacterOfCompactCartanParameter
    (h𝔱 : R.IsCompactCartan 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (lam : 𝔱 →ₗ[ℝ] ℂ) :
    ∃ χ : R.envelopingCenter → ℂ, R.IsInfinitesimalCharacterOfParameter 𝔱
      ((fun α => α ∘ₗ R.compactPartInclusion 𝔱) '' Δ) (lam ∘ₗ R.compactPartInclusion 𝔱) 0 χ := by
  obtain ⟨X₀, hX₀, rfl⟩ := hΔ
  let Δ := R.positiveRootsOf 𝔱 X₀
  let 𝔟 := 𝔱 ⊓ R.realKAlgebra
  let p := R.compactPartInclusion 𝔱
  let q : 𝔱 →ₗ[ℝ] 𝔟 := (LieSubalgebra.inclusion (le_inf le_rfl h𝔱.2)).toLinearMap
  have hp : Function.Surjective p := fun x => ⟨q x, rfl⟩
  have hrestrict (β : 𝔟 →ₗ[ℝ] ℂ) : (β.comp q).comp p = β :=
    LinearMap.ext fun _ => rfl
  have hspace (α : 𝔱 →ₗ[ℝ] ℂ) : R.rootSpace 𝔟 (α.comp p) = R.rootSpace 𝔱 α := by
    ext Y
    rw [R.mem_rootSpace, R.mem_rootSpace]
    exact ⟨fun h x => h (q x), fun h x => h (p x)⟩
  have hroot (α : 𝔱 →ₗ[ℝ] ℂ) : R.IsRoot 𝔟 (α.comp p) ↔ R.IsRoot 𝔱 α := by
    unfold IsRoot
    rw [hspace]
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨fun he => h (by simp [he]), hs⟩
    · rintro ⟨h, hs⟩
      exact ⟨fun he => h (LinearMap.ext fun x => LinearMap.congr_fun he (q x)), hs⟩
  have hΔ' : R.IsPositiveSystem 𝔟 ((fun α : 𝔱 →ₗ[ℝ] ℂ => α.comp p) '' Δ) := by
    refine ⟨q X₀, ?_, ?_⟩
    · intro β hβ
      rw [← hrestrict β] at hβ ⊢
      exact hX₀ _ ((hroot _).mp hβ)
    · ext β
      constructor
      · rintro ⟨α, ⟨hα, hpos⟩, rfl⟩
        exact ⟨(hroot _).mpr hα, hpos⟩
      · rintro ⟨hβ, hpos⟩
        refine ⟨β.comp q, ⟨(hroot _).mp ?_, hpos⟩, hrestrict β⟩
        rw [hrestrict]
        exact hβ
  let X := -Complex.I • R.complexCartanOne X₀
  obtain ⟨B, -, -, -, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  obtain ⟨W, _, _, π, w, χ, hw, hkill, hweight, hcentral⟩ :=
    B.exists_highestWeightModule (R.isLieAbelian_complexCartan h𝔱.1)
      (R.complexCartanForm (lam - rho Δ))
  refine ⟨χ, h𝔱.isEllipticCartan, hΔ', W, inferInstance, inferInstance, π, w, hw, ?_, ?_, ?_, hcentral⟩
  · intro β hβ Y hY
    obtain ⟨α, hα, rfl⟩ := hβ
    change Y ∈ R.rootSpace 𝔟 (α.comp p) at hY
    rw [hspace] at hY
    have hpos : 0 < (R.complexCartanForm α X).re := by
      simpa [X, map_smul, R.complexCartanForm_one, Complex.mul_re] using hα.2
    apply hkill Y
    exact (le_iSup₂ (f := fun (ψ : H → ℂ) (_ : 0 < (ψ X).re) =>
        (LieModule.weightSpace (R := ℂ) (L := H) R.complexLieAlgebra ψ :
          Submodule ℂ R.complexLieAlgebra))
      (R.complexCartanForm α) hpos)
      ((mem_weightSpace _ _).mpr (R.lie_eq_complexCartanForm hY))
  · intro Y
    have hρ := rho_image_comp_of_surjective p hp Δ
    change π ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) w =
      ((lam.comp p) Y - rho ((fun α : 𝔱 →ₗ[ℝ] ℂ => α.comp p) '' Δ) Y) • w
    rw [hρ]
    have hY : (R.complexCartanOne (p Y) : R.complexLieAlgebra) =
        (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra) := rfl
    simpa only [hY, R.complexCartanForm_one, LinearMap.sub_apply, LinearMap.comp_apply] using
      hweight (R.complexCartanOne (p Y))
  · intro Y
    have hY := (R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱).le Y.property
    have he : (Y : R.lieAlgebra) = 0 := (Submodule.mem_bot (R := ℝ)).mp hY
    simp [he]

end Langlands.RealReductive.RealReductiveGroup
