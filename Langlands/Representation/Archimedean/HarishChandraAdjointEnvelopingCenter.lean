import Langlands.Algebra.LieCasimir
import Langlands.Geometry.Manifold.BoundarylessOneParameterSubgroup
import Langlands.Geometry.Manifold.GroupAdjointDifferential
import Langlands.Representation.Archimedean.HarishChandraSymmetrizedPolynomial

/-! # Group adjoint invariants in the enveloping center -/

noncomputable section

open Langlands.Algebra Langlands.Geometry.Manifold
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ

private def realEnvelopingGenerator : 𝔤 →ₗ[ℝ] 𝔘 :=
  ((UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤ℂ)).toLinearMap.restrictScalars ℝ).comp
    (TensorProduct.mk ℝ ℂ 𝔤 1)

local notation "ιℝ" => realEnvelopingGenerator (G := G) I

private theorem generator_tmul (c : ℂ) (X : 𝔤) :
    UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X) = c • ιℝ X := by
  change _ = c • UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] X)
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem generator_lie (X Y : 𝔤) :
    ιℝ ⁅X, Y⁆ = ιℝ X * ιℝ Y - ιℝ Y * ιℝ X := by
  change UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] ⁅X, Y⁆) = _
  rw [show ((1 : ℂ) ⊗ₜ[ℝ] ⁅X, Y⁆ : 𝔤ℂ) = ⁅(1 : ℂ) ⊗ₜ[ℝ] X, (1 : ℂ) ⊗ₜ[ℝ] Y⁆ by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul], LieHom.map_lie]
  rfl

private theorem adjointEnveloping_at_one :
    adjointEnveloping I (1 : G) = AlgHom.id ℂ 𝔘 := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change adjointEnveloping I (1 : G) (UniversalEnvelopingAlgebra.ι ℂ X) =
    UniversalEnvelopingAlgebra.ι ℂ X
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    rw [adjointEnveloping_ι_tmul]
    exact congrArg (fun Y : 𝔤 ↦ UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] Y))
      (DFunLike.congr_fun (groupTangentConjugation_one (G := G) I) X)
  | add X Y hX hY => simp only [map_add, hX, hY]

variable [I.Boundaryless] [T2Space G]

private theorem hasDerivAt_adjoint_on_oneParameterSubgroup (Y X : 𝔤) :
    HasDerivAt
      (fun t ↦ groupTangentConjugation I
        (boundarylessOneParameterSubgroup Y (Multiplicative.ofAdd t)) X)
      ⁅Y, X⁆ 0 := by
  let γ : ℝ → G := fun t ↦ boundarylessOneParameterSubgroup Y (Multiplicative.ofAdd t)
  have h0 : γ 0 = 1 := map_one (boundarylessOneParameterSubgroup Y)
  have hA := hasDerivAt_groupTangentConjugation I h0
    (isMIntegralCurve_boundarylessOneParameterSubgroup Y).continuous.continuousAt
    (hasDerivAt_boundarylessOneParameterSubgroup Y)
  rw [← continuousLieAdjoint_apply I]
  exact (ContinuousLinearMap.apply (E' := E) ℝ E X).hasFDerivAt.comp_hasDerivAt 0 hA

private def adjointOrbitDerivative (Y : 𝔤) : Submodule ℂ 𝔘 where
  carrier := {a | ∀ ℓ : 𝔘 →ₗ[ℂ] ℂ,
    HasDerivAt (fun t ↦ ℓ (adjointEnveloping I
      (boundarylessOneParameterSubgroup Y (Multiplicative.ofAdd t)) a))
      (ℓ (ιℝ Y * a - a * ιℝ Y)) 0}
  zero_mem' := by
    intro ℓ
    simpa only [map_zero, mul_zero, zero_mul, sub_self] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  add_mem' := by
    intro a b ha hb ℓ
    simpa only [map_add, mul_add, add_mul, add_sub_add_comm, Pi.add_apply] using
      (ha ℓ).fun_add (hb ℓ)
  smul_mem' := by
    intro c a ha ℓ
    simpa only [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, Pi.smul_apply] using
      (ha ℓ).fun_const_smul c

private theorem one_mem_adjointOrbitDerivative (Y : 𝔤) :
    1 ∈ adjointOrbitDerivative I Y := by
  intro ℓ
  simpa only [map_one, mul_one, one_mul, sub_self, map_zero] using
    hasDerivAt_const (0 : ℝ) (ℓ 1)

private theorem mul_realGenerator_mem_adjointOrbitDerivative
    (Y X : 𝔤) {a : 𝔘} (ha : a ∈ adjointOrbitDerivative I Y) :
    a * ιℝ X ∈ adjointOrbitDerivative I Y := by
  classical
  intro ℓ
  let b := Module.finBasis ℝ 𝔤
  let e := fun i ↦ ιℝ (b i)
  let γ : ℝ → G := fun t ↦ boundarylessOneParameterSubgroup Y (Multiplicative.ofAdd t)
  let V := fun t ↦ groupTangentConjugation I (γ t) X
  let W := ιℝ Y * a - a * ιℝ Y
  have hs (v : 𝔘) (Z : 𝔤) :
      ∑ i, b.repr Z i • ℓ (v * e i) = ℓ (v * ιℝ Z) := by
    let T := (ℓ.restrictScalars ℝ).comp ((LinearMap.mulLeft ℝ v).comp ιℝ)
    simpa only [map_sum, map_smul, e, T, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.mulLeft_apply] using congrArg T (b.sum_repr Z)
  have hcoeff (i) : HasDerivAt (fun t ↦ b.repr (V t) i) (b.repr ⁅Y, X⁆ i) 0 := by
    let L : E →ₗ[ℝ] ℝ := b.coord i
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_adjoint_on_oneParameterSubgroup I Y X)
  have hfactor (i) : HasDerivAt (fun t ↦ ℓ (adjointEnveloping I (γ t) a * e i))
      (ℓ (W * e i)) 0 :=
    ha (ℓ.comp (LinearMap.mulRight ℂ (e i)))
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ (hcoeff i).fun_smul (hfactor i))
  have hf : (fun t ↦ ∑ i, b.repr (V t) i • ℓ (adjointEnveloping I (γ t) a * e i)) =
      (fun t ↦ ℓ (adjointEnveloping I (γ t) (a * ιℝ X))) := by
    funext t
    rw [hs, map_mul (adjointEnveloping I (γ t)) a (ιℝ X)]
    change _ = ℓ (adjointEnveloping I (γ t) a *
      adjointEnveloping I (γ t) (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] X)))
    rw [adjointEnveloping_ι_tmul]
    rfl
  have hγ0 : γ 0 = 1 := map_one (boundarylessOneParameterSubgroup Y)
  have hV0 : V 0 = X := by
    change groupTangentConjugation I (γ 0) X = X
    rw [hγ0]
    exact DFunLike.congr_fun (groupTangentConjugation_one (G := G) I) X
  rw [hf] at hd
  simp only [hγ0, adjointEnveloping_at_one, AlgHom.id_apply, hV0, Finset.sum_add_distrib, hs] at hd
  convert hd using 1
  rw [← map_add, generator_lie]
  congr 1
  dsimp [W]
  noncomm_ring

private theorem mul_generator_mem_adjointOrbitDerivative
    (Y : 𝔤) (X : 𝔤ℂ) {a : 𝔘} (ha : a ∈ adjointOrbitDerivative I Y) :
    a * UniversalEnvelopingAlgebra.ι ℂ X ∈ adjointOrbitDerivative I Y := by
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    rw [generator_tmul, mul_smul_comm]
    exact (adjointOrbitDerivative I Y).smul_mem c
      (mul_realGenerator_mem_adjointOrbitDerivative I Y X ha)
  | add X Z hX hZ =>
    simpa only [map_add, mul_add] using (adjointOrbitDerivative I Y).add_mem hX hZ

private theorem mem_adjointOrbitDerivative (Y : 𝔤) (a : 𝔘) :
    a ∈ adjointOrbitDerivative I Y := by
  obtain ⟨d, hd⟩ := UniversalEnveloping.exists_mem_degreeFiltration ℂ 𝔤ℂ a
  change a ∈ UniversalEnveloping.degreeOne ℂ 𝔤ℂ ^ d at hd
  induction hd using Submodule.pow_induction_on_right' with
  | algebraMap c =>
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (adjointOrbitDerivative I Y).smul_mem c (one_mem_adjointOrbitDerivative I Y)
  | add x y i hx hy ihx ihy =>
    exact (adjointOrbitDerivative I Y).add_mem ihx ihy
  | mul_mem i x hx ih m hm =>
    obtain ⟨c, hc, v, hv, rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hc
    obtain ⟨X, rfl⟩ := hv
    rw [mul_add]
    apply (adjointOrbitDerivative I Y).add_mem
    · simpa only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] using
        (adjointOrbitDerivative I Y).smul_mem r ih
    · exact mul_generator_mem_adjointOrbitDerivative I Y X ih

/-- Every complex linear functional differentiates the adjoint orbit to the
corresponding infinitesimal commutator. -/
theorem hasDerivAt_adjointEnveloping_on_oneParameterSubgroup (Y : 𝔤) (a : 𝔘)
    (ℓ : 𝔘 →ₗ[ℂ] ℂ) :
    let y := UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y)
    HasDerivAt (fun t ↦ ℓ (adjointEnveloping I
      (boundarylessOneParameterSubgroup Y (Multiplicative.ofAdd t)) a))
      (ℓ (y * a - a * y)) 0 :=
  mem_adjointOrbitDerivative I Y a ℓ

/-- A group adjoint invariant is central in the complex enveloping algebra. -/
theorem mem_center_of_adjointEnveloping_fixed (a : 𝔘)
    (ha : ∀ g : G, adjointEnveloping I g a = a) : a ∈ Subalgebra.center ℂ 𝔘 := by
  have hreal (Y : 𝔤) : ιℝ Y * a = a * ιℝ Y := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    have hd := hasDerivAt_adjointEnveloping_on_oneParameterSubgroup I Y a ℓ
    have hc : (fun t ↦ ℓ (adjointEnveloping I
        (boundarylessOneParameterSubgroup Y (Multiplicative.ofAdd t)) a)) =
        (fun _ : ℝ ↦ ℓ a) := funext fun _ ↦ congrArg ℓ (ha _)
    dsimp at hd
    rw [hc] at hd
    exact hd.unique (hasDerivAt_const (0 : ℝ) (ℓ a))
  let S := Subalgebra.centralizer ℂ {a}
  have hcomplex (X : 𝔤ℂ) : UniversalEnvelopingAlgebra.ι ℂ X ∈ S := by
    induction X using TensorProduct.inductionOn with
    | tmul c X =>
      rw [generator_tmul]
      apply S.smul_mem
      apply (Subalgebra.mem_centralizer_iff ℂ).mpr
      intro v hv
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact (hreal X).symm
    | add X Z hX hZ =>
      simpa only [map_add] using S.add_mem hX hZ
  have hle : Algebra.adjoin ℂ (Set.range (UniversalEnvelopingAlgebra.ι ℂ : 𝔤ℂ → 𝔘)) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨X, rfl⟩
    exact hcomplex X
  rw [LieCasimir.enveloping_adjoin_range] at hle
  apply Subalgebra.mem_center_iff.mpr
  intro b
  exact ((Subalgebra.mem_centralizer_iff ℂ).mp
    (hle (show b ∈ (⊤ : Subalgebra ℂ 𝔘) from trivial)) _ (Set.mem_singleton a)).symm

/-- The symmetrized conormal polynomial belongs to the enveloping center. -/
theorem harishChandraSymmetrizedPolynomial_mem_center (hG : IsHarishChandraClass (G := G) I) :
    harishChandraSymmetrizedPolynomial I hG ∈ Subalgebra.center ℂ 𝔘 :=
  mem_center_of_adjointEnveloping_fixed I _ (adjointEnveloping_harishChandraSymmetrizedPolynomial I hG)

/-- The symmetrized conormal polynomial as an element of the enveloping center. -/
def harishChandraCentralOperator (hG : IsHarishChandraClass (G := G) I) : Subalgebra.center ℂ 𝔘 :=
  ⟨harishChandraSymmetrizedPolynomial I hG, harishChandraSymmetrizedPolynomial_mem_center I hG⟩

end Langlands.Archimedean
