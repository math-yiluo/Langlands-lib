import Langlands.TraceFormula.DivisionRationalOrbitSupport

/-! # Regularity in a central simple completion chart -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2300
set_option maxHeartbeats 2700000

open CategoryTheory Langlands.CentralSimple
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

section Localization

variable {F K A B : Type} [Field F] [Field K] [Algebra F K]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
  [Ring B] [Algebra F B] [FiniteDimensional F B] [Algebra.IsCentral F B] [IsSimpleRing B]

/-- The reduced polynomial is intrinsic to the algebra. -/
theorem reducedCharpoly_algEquiv (e : A ≃ₐ[F] B) (a : A) :
    reducedCharpoly F B (e a) = reducedCharpoly F A a := by
  let A₀ : CSA F := { toAlgCat := AlgCat.of F A }
  let B₀ : CSA F := { toAlgCat := AlgCat.of F B }
  let L := finiteGaloisSplittingField F B
  let s := finiteGaloisSplittingChart F B
  let t := (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e).trans s
  apply Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
  change (reducedCharpoly F B₀ (e a)).map (algebraMap F L) =
    (reducedCharpoly F A₀ a).map (algebraMap F L)
  rw [reducedCharpoly_map_chart_fintype B₀ s, reducedCharpoly_map_chart_fintype A₀ t]
  simp only [t, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_refl, id_eq, AlgEquiv.coe_toAlgHom]

/-- A completion chart computes the localization of the rational reduced polynomial. -/
theorem reducedCharpoly_completionChart
    {Δ : Type} [Ring Δ] [IsSimpleRing Δ] [Algebra K Δ] [FiniteDimensional K Δ] [Algebra.IsCentral K Δ]
    (t : K ⊗[F] A ≃ₐ[K] Δ) (a : A) :
    reducedCharpoly K Δ (t (1 ⊗ₜ[F] a)) = (reducedCharpoly F A a).map (algebraMap F K) := by
  let A₀ : CSA F := { toAlgCat := AlgCat.of F A }
  let B₀ := Langlands.Brauer.baseChange K A₀
  let : Algebra.IsCentral K (K ⊗[F] A) := B₀.isCentral
  let : IsSimpleRing (K ⊗[F] A) := B₀.isSimple
  let : FiniteDimensional K (K ⊗[F] A) := B₀.fin_dim
  exact (reducedCharpoly_algEquiv t _).trans
    (reducedCharpoly_baseChange A₀ K a)

end Localization

variable (K A : Type) [Field K] [Ring A] [IsSimpleRing A]
  [Algebra K A] [FiniteDimensional K A] [Algebra.IsCentral K A]

/-- A unit in a central simple algebra over a local field is regular semisimple if
its reduced characteristic polynomial is separable. The predicate works over any field. -/
def IsRegularCompletionUnit (x : Aˣ) : Prop :=
  (reducedCharpoly K A (x : A)).Separable

/-- The reduced characteristic polynomial is constant on unit-conjugacy classes. -/
theorem reducedCharpoly_completionUnit_conj (x z : Aˣ) :
    reducedCharpoly K A ((z⁻¹ * x * z : Aˣ) : A) = reducedCharpoly K A (x : A) := by
  let L := finiteGaloisSplittingField K A
  let e := finiteGaloisSplittingChart K A
  let j := e.toMonoidHom.comp (Algebra.TensorProduct.includeRight :
    A →ₐ[K] L ⊗[K] A).toMonoidHom
  let z' := Units.map j z
  apply Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective K L)
  rw [reducedCharpoly_map_chart K A e, reducedCharpoly_map_chart K A e]
  change (j ((z⁻¹ * x * z : Aˣ) : A)).charpoly = (j (x : A)).charpoly
  have hinv : j ((z⁻¹ : Aˣ) : A) = ((z'⁻¹ : _ˣ) : _) := by
    change (Units.map j z⁻¹).val = _
    rw [map_inv]
  simp only [Units.val_mul, map_mul, hinv, show j (z : A) = z'.val from rfl]
  rw [Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj' z' (j (x : A))

/-- Regularity is invariant under conjugation by units. -/
theorem IsRegularCompletionUnit.conjugate {K A : Type} [Field K] [Ring A] [IsSimpleRing A]
    [Algebra K A] [FiniteDimensional K A] [Algebra.IsCentral K A] {x : Aˣ}
    (hx : IsRegularCompletionUnit K A x) (z : Aˣ) : IsRegularCompletionUnit K A (z⁻¹ * x * z) := by
  unfold IsRegularCompletionUnit
  rwa [reducedCharpoly_completionUnit_conj]

end Langlands.Shimura.HarrisClozel
