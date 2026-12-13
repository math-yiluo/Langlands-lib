import Langlands.Representation.RealReductive.CompactCartanOrbitalSmoothExtensionStatement
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.CartanExponentialDiscriminant
import Langlands.Representation.RealReductive.CompactCartanSliceRoots
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Descent of the shifted orbital integral to the compact Cartan -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory
open scoped ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

private theorem orbital_descend [ConnectedSpace G] (ht : R.IsCompactCartan 𝔱) {p : 𝔱 → ℂ}
    (hp : Continuous p)
    (he : ∀ X Y : 𝔱, R.exp X = R.exp Y → R.IsRegular (R.exp X) → p X = p Y) :
    ∃ φ : R.compactCartanSubgroup 𝔱 → ℂ, Continuous φ ∧
      ∀ (X : 𝔱) (t : R.compactCartanSubgroup 𝔱), (t : G) = R.exp X → φ t = p X := by
  have hadd (X Y : 𝔱) : R.exp (X + Y : 𝔱) = R.exp X * R.exp Y :=
    R.exp_add_of_commute (R.commute_of_mem_cartan ht.1 X.property Y.property)
  have he' (X Y : 𝔱) (h : R.exp X = R.exp Y) : p X = p Y := by
    have hper : R.exp (Y - X : 𝔱) = 1 := by
      apply mul_left_cancel (a := R.exp X)
      rw [← hadd, add_sub_cancel, mul_one, h]
    have heq : Set.EqOn p (fun Z => p (Z + (Y - X))) {Z : 𝔱 | R.IsRegular (R.exp Z)} :=
      fun Z hZ => he Z _ (by rw [hadd, hper, mul_one]) hZ
    have hc := heq.closure hp (hp.comp (continuous_id.add continuous_const))
    simpa using hc ((R.weylDiscriminant_cartanExponential ht.1).2.2 X)
  let e : Multiplicative 𝔱 →* R.compactCartanSubgroup 𝔱 :=
    { toFun := fun X => ⟨R.exp X.toAdd, (compactCartanCharacterData R 𝔱 ht).1 X.toAdd⟩
      map_one' := Subtype.ext R.exp_zero
      map_mul' := fun X Y => Subtype.ext (hadd X.toAdd Y.toAdd) }
  have hsurj : Function.Surjective e := by
    intro t
    obtain ⟨X,hX⟩ := compactCartanExponential R 𝔱 ht t
    exact ⟨Multiplicative.ofAdd X, Subtype.ext hX⟩
  have hcont : Continuous e :=
    (R.continuous_exp.comp (continuous_subtype_val.comp continuous_toAdd)).subtype_mk _
  have := R.t2Space
  have := R.compactSpace_compactCartanSubgroup ht
  have hq := (e.isOpenMap_of_sigmaCompact hsurj hcont).isQuotientMap hcont hsurj
  choose a ha using compactCartanExponential R 𝔱 ht
  refine ⟨p ∘ a, hq.continuous_iff.mpr ?_, fun X t h => he' _ _ ((ha t).trans h)⟩
  have hc : (p ∘ a) ∘ e = p ∘ Multiplicative.toAdd := funext fun X => he' _ _ (ha (e X))
  rw [hc]
  exact hp.comp continuous_toAdd

private theorem shift_denominator (ht : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (X : 𝔱) :
    (∏ᶠ α ∈ Δ, (1 - Complex.exp (α X))) =
      (-1 : ℂ) ^ (R.positiveRootsFinset ht hΔ).card *
        (Complex.exp (rho Δ X) * Complex.exp (rho Δ X)) *
          (∏ᶠ α ∈ Δ, (1 - Complex.exp (-(α X)))) := by
  classical
  let P := R.positiveRootsFinset ht hΔ
  have hP : (P : Set (𝔱 →ₗ[ℝ] ℂ)) = Δ := Set.ext fun _ => R.mem_positiveRootsFinset ht hΔ
  have hprod (g : (𝔱 →ₗ[ℝ] ℂ) → ℂ) : (∏ᶠ α ∈ Δ, g α) = ∏ α ∈ P, g α := by
    rw [← hP, finprod_mem_coe_finset]
  have hr : ∑ α ∈ P, α X = rho Δ X + rho Δ X := by
    rw [← LinearMap.sum_apply, R.sum_positiveRootsFinset_eq_two_rho ht hΔ, two_nsmul,
      LinearMap.add_apply]
  rw [hprod, hprod, ← Complex.exp_add, ← hr, Complex.exp_sum, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro α _
  rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ring

/-- The negative half-sum convention gives a smooth function whose untwisted
version descends continuously to the compact Cartan, even across singular elements. -/
theorem AgreesWithCompactCartanIntegral.descend [ConnectedSpace G]
    (ht : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    [MeasurableSpace R.zeroGroup] {μ : Measure R.zeroGroup} {f : G → ℂ} {E : 𝔱 → ℂ}
    (hE : ContDiff ℝ ∞ E) (h : R.AgreesWithCompactCartanIntegral 𝔱 Δ μ f E) :
    ∃ (φ : R.compactCartanSubgroup 𝔱 → ℂ) (F : 𝔱 → ℂ),
      Continuous φ ∧ ContDiff ℝ ∞ F ∧
      (∀ (X : 𝔱) (t : R.compactCartanSubgroup 𝔱), (t : G) = R.exp X →
        F X = Complex.exp (-(rho Δ X)) * φ t) ∧
      (∀ (X : 𝔱) (t : R.compactCartanSubgroup 𝔱), (t : G) = R.exp X → R.IsRegular (t : G) →
        φ t = (∏ᶠ α ∈ Δ, (1 - Complex.exp (α X))) *
          ∫ x : R.zeroGroup, f ((x : G)⁻¹ * (t : G) * (x : G)) ∂μ) ∧
      F = fun X => (-1 : ℂ) ^ (R.positiveRootsFinset ht hΔ).card * E X := by
  let s := (-1 : ℂ) ^ (R.positiveRootsFinset ht hΔ).card
  let F (X : 𝔱) := s * E X
  let p (X : 𝔱) := Complex.exp (rho Δ X) * F X
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul hE
  have hp : Continuous p :=
    (Complex.continuous_exp.comp (rho Δ).continuous_of_finiteDimensional).mul hF.continuous
  have hp' (X : 𝔱) (hr : R.IsRegular (R.exp X)) :
      p X = (∏ᶠ α ∈ Δ, (1 - Complex.exp (α X))) *
        ∫ x : R.zeroGroup, f ((x : G)⁻¹ * R.exp X * (x : G)) ∂μ := by
    dsimp only [p, F, s]
    rw [h X hr, shift_denominator ht hΔ X]
    ring
  have he (X Y : 𝔱) (heq : R.exp X = R.exp Y) (hr : R.IsRegular (R.exp X)) : p X = p Y := by
    rw [hp' X hr, hp' Y (heq ▸ hr), heq]
    congr 1
    have hfin : Δ.Finite := (compactCartanCharacterData R 𝔱 ht).2.2.1.subset
      fun _ hα => IsPositiveSystem.isRoot R 𝔱 hΔ hα
    rw [finprod_mem_eq_finite_toFinset_prod _ hfin, finprod_mem_eq_finite_toFinset_prod _ hfin]
    apply Finset.prod_congr rfl
    intro α hα
    obtain ⟨Z,hZ,hne⟩ := (R.rootSpace 𝔱 α).ne_bot_iff.mp
      (IsPositiveSystem.isRoot R 𝔱 hΔ (hfin.mem_toFinset.mp hα)).2
    congr 1
    apply smul_left_injective ℂ hne
    dsimp only
    rw [← R.complexAdjoint_exp_apply_of_mem_cartanRootSpace hZ X, heq,
      R.complexAdjoint_exp_apply_of_mem_cartanRootSpace hZ Y]
  obtain ⟨φ,hφ,hpφ⟩ := orbital_descend ht hp he
  refine ⟨φ, F, hφ, hF, ?_, ?_, rfl⟩
  · intro X t heq
    rw [hpφ X t heq, show p X = Complex.exp (rho Δ X) * F X from rfl, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
  · intro X t heq hr
    rw [hpφ X t heq, heq, hp' X (heq ▸ hr)]

/-- A constant normalization also scales the value of every coroot derivative word. -/
theorem coroot_derivatives_const_mul (R : RealReductiveGroup A G)
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (L : List (𝔱 →ₗ[ℝ] ℂ)) (s : ℂ) (E : 𝔱 → ℂ) :
    L.foldr (fun α (g : 𝔱 → ℂ) X => deriv (fun t : ℝ => g (X + t • R.corootVector 𝔱 α)) 0)
        (fun X => s * E X) =
      fun X => s * L.foldr (fun α (g : 𝔱 → ℂ) Y =>
        deriv (fun t : ℝ => g (Y + t • R.corootVector 𝔱 α)) 0) E X := by
  induction L with
  | nil => rfl
  | cons α L ih =>
    funext X
    simp only [List.foldr_cons, ih, deriv_const_mul_field]

/-- Choose a positive system by using a regular group exponential. -/
theorem exists_positiveSystem_word (ht : R.IsCompactCartan 𝔱) :
    ∃ (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (L : List (𝔱 →ₗ[ℝ] ℂ)),
      R.IsPositiveSystem 𝔱 Δ ∧ L.Nodup ∧ (∀ α, α ∈ L ↔ α ∈ Δ) := by
  obtain ⟨X,hX⟩ := (R.weylDiscriminant_cartanExponential ht.1).2.2.nonempty
  let t : R.compactCartanSubgroup 𝔱 := ⟨R.exp X, (compactCartanCharacterData R 𝔱 ht).1 X⟩
  have hreg : R.IsRegularElement 𝔱 X := by
    intro α hα he
    obtain ⟨Z,hZ,hne⟩ := (R.rootSpace 𝔱 α).ne_bot_iff.mp hα.2
    apply complexAdjoint_ne_self_of_regular_compactCartan ht.1 t hX hα.1 hZ hne
    change R.complexAdjoint (R.exp X) Z = Z
    rw [R.complexAdjoint_exp_apply_of_mem_cartanRootSpace hZ X, he, Complex.exp_zero, one_smul]
  let Δ := R.positiveRootsOf 𝔱 X
  have hΔ : R.IsPositiveSystem 𝔱 Δ := ⟨X, hreg, rfl⟩
  let P := R.positiveRootsFinset ht hΔ
  exact ⟨Δ, P.toList, hΔ, P.nodup_toList, fun _ =>
    Finset.mem_toList.trans (R.mem_positiveRootsFinset ht hΔ)⟩

end Langlands.RealReductive.RealReductiveGroup
