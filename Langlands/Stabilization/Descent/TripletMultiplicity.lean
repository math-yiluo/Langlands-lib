import Langlands.Stabilization.Coefficient.Geometry

/-! # The two multiplicities of a triplet in geometric descent -/

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter

/-- MW VI.6.5 (4) at the level of the two stabilizer counts. The subgroup
`N` represents the preimage of the fixed relative Weyl group and `T` the
stabilizer of a triplet, in common matrix coordinates. -/
def TripletMultiplicityStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {L R : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {b : W → ComplexGL R.n}
    (D : EndoscopicDatum L a) (E : EndoscopicDatum R b)
    (ι : ComplexGL R.n →* ComplexGL L.n), Function.Injective ι →
    ∀ N T : Subgroup (ComplexGL L.n),
    let M := R.dual.map ι
    let H := E.dual.map ι
    let A := E.aut.map ι
    let Z := fixedG L
    let U := (fixedG R).map ι
    let w := M.relIndex N
    let w' := H.relIndex (T ⊓ D.dual)
    let n₁ := (T ⊔ D.dual).relIndex D.aut
    let n₂ := (T ⊔ M).relIndex N * ((T ⊓ M) ⊔ U).relIndex A
    M ≤ N → N ≤ Subgroup.normalizer (M : Set _) →
    T ≤ N → T ≤ D.aut → T ≤ Subgroup.normalizer (H : Set _) →
    T ⊓ M ≤ A → H ≤ T ⊓ D.dual →
    Z ≤ T → Z ≤ U → Z ⊓ D.dual ≤ H → U ⊓ T ≤ H ⊔ Z →
    barredAutOrder D ≠ 0 → barredAutOrder E ≠ 0 → w ≠ 0 → w' ≠ 0 →
    let d := (H ⊔ Z).relIndex T
    n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ d ≠ 0 ∧
    n₁ * d = barredAutOrder D * w' ∧ n₂ * d = w * barredAutOrder E ∧
    w * n₁ * barredAutOrder E = w' * n₂ * barredAutOrder D

end Langlands.Stabilization.Descent
