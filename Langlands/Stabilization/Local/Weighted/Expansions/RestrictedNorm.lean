import Langlands.Stabilization.Local.Weighted.Expansions.NormNaturality

/-! # Restricting the system of norm equations to the ground field -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open scoped TensorProduct Classical
open GroupScheme.WeilGm GroupScheme.splitTorus NormRows

universe u

namespace NormRows

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The coefficient identification for rational points of restriction of scalars. -/
def evaluate : (K ⊗[k] k)ˣ ≃* Kˣ :=
  Units.mapEquiv (Algebra.TensorProduct.rid k K K).toMulEquiv

variable (R : Type u) [CommRing R] [Algebra k R] [Algebra (AlgebraicClosure K) R]
    [IsScalarTower k (AlgebraicClosure K) R]

/-- The geometric evaluation of the units of a restricted scalar algebra. -/
def evaluateSplit [CharZero k] [FiniteDimensional k K] :
    (K ⊗[k] R)ˣ ≃* ((K →ₐ[k] AlgebraicClosure K) → Rˣ) :=
  (Units.mapEquiv (decompositionTensorEquiv k (AlgebraicClosure K) K R _
    (separableEmbeddingDecomposition k K (AlgebraicClosure K)
      (fun _ => IsAlgClosed.splits _))).toMulEquiv).trans MulEquiv.piUnits

/-- A choice of extension of the first-factor scalars, evaluated over `R`. -/
def extend (a : AlgebraicClosure K →ₐ[K] K ⊗[k] AlgebraicClosure K) :
    AlgebraicClosure K →ₐ[K] K ⊗[k] R :=
  (Algebra.TensorProduct.lTensor (S := K) K (IsScalarTower.toAlgHom k (AlgebraicClosure K) R)).comp a

variable {K R} {J : Type u} [Fintype J] {I : Type} [Fintype I] {N : ℕ}
    {T : Type u} [CommGroup T]

/-- Chart on restricted tensor equations, with one copy of the free coordinates
for each embedding of `K` over `k`. -/
def restrictedChart [CharZero k] [CharZero K] [FiniteDimensional k K]
    (a : AlgebraicClosure K →ₐ[K] K ⊗[k] AlgebraicClosure K)
    (E : J → (I → ZMod N) → IntermediateField K (AlgebraicClosure K))
    [∀ j m, FiniteDimensional K (E j m)] (j₀ : J) (i : T →* (I → (K ⊗[k] R)ˣ)) :
    Points E i (monomials I N (K ⊗[k] R)) → T × (Index E j₀ × (K →ₐ[k] AlgebraicClosure K) → Rˣ) :=
  let d := extend k K R a
  letI := d.toRingHom.toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) (K ⊗[k] R) :=
    IsScalarTower.of_algebraMap_eq fun x => (d.commutes x).symm
  fun w => ((chart E j₀ i w).1, fun p => evaluateSplit k K R ((chart E j₀ i w).2 p.1) p.2)

end NormRows

/-- Images at the ground field and geometric charts after restriction of scalars. -/
def RestrictedNormStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (k : Type u) [Field k] [CharZero k]
    [Algebra k F.Carrier] [FiniteDimensional k F.Carrier]
    {I : Type} [Fintype I] (N : ℕ) [NeZero N] (V : Subgroup (I → F.Carrierˣ)),
    (powMonoidHom N).range ≤ V →
    letI := Algebra.charZero_of_charZero (Padic p) F.Carrier
    ∃ (J : Type u) (_ : Fintype J) (j₀ : J)
      (E : J → (I → ZMod N) → IntermediateField F.Carrier (AlgebraicClosure F.Carrier))
      (_ : ∀ j m, FiniteDimensional F.Carrier (E j m))
      (a : AlgebraicClosure F.Carrier →ₐ[F.Carrier] F.Carrier ⊗[k] AlgebraicClosure F.Carrier),
      (∀ j m, IsAbelianGalois F.Carrier (E j m)) ∧
      (∀ {T : Type u} [CommGroup T] (i : T →* (I → (F.Carrier ⊗[k] k)ˣ)) (t : T),
        t ∈ (projection E i).range ↔ (fun l => evaluate k F.Carrier (i t l)) ∈ V) ∧
      Finite (Index E j₀ × (F.Carrier →ₐ[k] AlgebraicClosure F.Carrier)) ∧
      ConnectedSpace (laurentGroupScheme (Index E j₀ × (F.Carrier →ₐ[k] AlgebraicClosure F.Carrier))
        (CommRingCat.of (AlgebraicClosure F.Carrier))).X.left ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra (AlgebraicClosure F.Carrier) R]
        [IsScalarTower k (AlgebraicClosure F.Carrier) R] {T : Type u} [CommGroup T]
        (i : T →* (I → (F.Carrier ⊗[k] R)ˣ)), Function.Bijective (restrictedChart k a E j₀ i)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RestrictedNormStatement
