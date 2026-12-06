import Langlands.BaseChange.IntegralRestrictionMultiplication
import Langlands.BaseChange.SubfieldCommutantGroup
import Langlands.BushnellKutzko.StratumSemilinearTransport

/-! # The restriction coordinates of the descended multiplication operator -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko SubfieldCommutantGroup ValuativeRel
open scoped Matrix

universe u v w z

/-- In the integral commutant coordinates on a field tower, the lower multiplication
operator is integrally conjugate to the prescribed restriction of scalars. -/
def HoweFactorizationLowerRestrictionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] {D : Type v} [Field D] [ValuativeRel D]
    {K : Type w} [Field K] [ValuativeRel K] {M : Type z} [Field M] [ValuativeRel M]
    [Algebra F D] [Algebra F K] [Algebra D K] [IsScalarTower F D K]
    [Algebra D M] [Algebra M K] [IsScalarTower D M K]
    {n t r m : ℕ} (ht : t = m * r) (b : K ≃ₗ[F] (Fin n → F)) (a : Kˣ)
    (c : Module.Basis (Fin r) D M) (d : Module.Basis (Fin m) M K),
    (∀ x : M, x ∈ 𝒪[M] ↔ ∀ i, c.repr x i ∈ 𝒪[D]) →
    (∀ x : K, x ∈ 𝒪[K] ↔ ∀ i, d.repr x i ∈ 𝒪[M]) →
    (∀ x : K, x ∈ 𝒪[K] ↔ ∀ i, b x i ∈ 𝒪[F]) →
    let V := Fin n → F
    let : Module D V := b.symm.toAddEquiv.module D
    let : IsScalarTower F D V := b.symm.isScalarTower D
    ∀ (B : Module.Basis (Fin t) D V) (x : subfieldCommutant F D n) (y : GL (Fin t) D),
      (∀ v : V, (∀ j, v j ∈ 𝒪[F]) ↔ ∀ i, B.repr v i ∈ 𝒪[D]) →
      (Matrix.toLin B B y.val = subfieldLinearMap x) →
      Matrix.GeneralLinearGroup.toLin (x : GL (Fin n) F) = unitsConj b (subfieldUnits F K K a) →
      ∃ k : GL (Fin (m * r)) 𝒪[D],
        let g := Matrix.GeneralLinearGroup.map (𝒪[D]).subtype k
        restrictionEmbedding c m (multiplicationMatrix d a) =
          g * GeneralLinear.reindex (finCongr ht) y * g⁻¹

/-- Proof of `HoweFactorizationLowerRestrictionStatement`. -/
theorem howeFactorizationLowerRestriction : HoweFactorizationLowerRestrictionStatement.{u, v, w, z} := by
  intro F _ _ D _ _ K _ _ M _ _ _ _ _ _ _ _ _ n t r m ht b a c d hc hd hb V _ _ B x y hB hx ha
  let bD : V ≃ₗ[D] K := b.symm.toAddEquiv.linearEquiv D
  let B₀ := B.map bD
  have hB₀ (s : K) : s ∈ 𝒪[K] ↔ ∀ i, B₀.repr s i ∈ 𝒪[D] := (hb s).trans (hB (b s))
  have hy : y = multiplicationMatrix B₀ a := by
    apply Units.ext
    change y.val = Algebra.leftMulMatrix B₀ (a : K)
    ext i j
    rw [← LinearMap.toMatrix_toLin B B y.val, LinearMap.toMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul, hx]
    have hxa (v : V) : subfieldLinearMap x v = b ((a : K) * b.symm v) :=
      congrArg (fun u : (Module.End F V)ˣ => (u : Module.End F V) v) ha
    rw [hxa]
    rfl
  let e := finCongr ht
  let B₁ := B₀.reindex e
  have hB₁ (s : K) : s ∈ 𝒪[K] ↔ ∀ i, B₁.repr s i ∈ 𝒪[D] := by
    rw [hB₀]
    simp only [B₁, Module.Basis.repr_reindex_apply]
    exact e.symm.surjective.forall
  have hy' : GeneralLinear.reindex e y = multiplicationMatrix B₁ a := by
    rw [hy]
    apply Units.ext
    ext i j
    change Algebra.leftMulMatrix B₀ (a : K) (e.symm i) (e.symm j) =
      Algebra.leftMulMatrix B₁ (a : K) i j
    simp only [Algebra.leftMulMatrix_eq_repr_mul, B₁,
      Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
  obtain ⟨k, hk⟩ := integralRestrictionMultiplication c d B₁ hc hd hB₁
  exact ⟨k, hy' ▸ hk a⟩

end Langlands.BaseChange
