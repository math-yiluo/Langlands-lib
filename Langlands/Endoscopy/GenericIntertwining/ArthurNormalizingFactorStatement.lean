import Langlands.Endoscopy.GenericIntertwining.ArthurNormalizingFactor

/-! # Multiplicativity and Weyl invariance of Arthur's normalizing factors

For Arthur's normalizing factors `r_{Q'|Q}(φ_λ)` built from weight data
(`ArthurNormalization.normalizingFactor`): (1) they are multiplicative along additive chamber
distances, which is the input `ScalarAdditiveOn` of the gallery reduction of Arthur's (2.3.9);
(2) they are unchanged under a Weyl lift that transports the weight data, which is the
equality of normalizing factors needed for the conjugation property (2.3.8).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ArthurNormalization Aubert.General
open _root_.Langlands.LocalFactor.CommonClosure

universe u v g w z t

/-- Let `F` be a p-adic field, `E` an extension in its common closure, `C` conventions for the
local factors, `G` a topological group with standard parabolic decompositions `std`.
(1) If the root Levi subgroups of a subgroup `M` form a finite set, then for weight data `Δ`
and every twist `λ`, the normalizing factors `r_{Q'|Q}(φ_λ)` of `Δ` satisfy
`r_{Q''|Q} = r_{Q''|Q'} r_{Q'|Q}` whenever
`chamberDistance std M Q Q'' = chamberDistance std M Q Q' + chamberDistance std M Q' Q''`.
(2) Let `x : Lift D E'` carry `Q, Q'` (Levi factor `D.M`) to `Q₁, Q₁'` (Levi factor `E'.M`), and
let `Δ` and `Δ'` be weight data for `D.M` and `E'.M` with dual weights in `W` and `W'`. Suppose
a bijection `e : W ≃ W'` transports the weights: for every root Levi subgroup `L` separating
`Q` and `Q'`, with `H = Q.P ∩ L`, the weights of `Δ'` at `(x̃ L x̃⁻¹, x̃ H x̃⁻¹)` are the
images under `e` of the weights of `Δ` at `(L, H)`, and for each such weight `β` the pair
`Δ'.pair (e β)` is equivalent to `Δ.pair β` and the exponents at `λ` agree. Then
`r'_{Q₁'|Q₁}(φ_λ) = r_{Q'|Q}(φ_λ)`. -/
def ArthurNormalizingFactorStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (C : Conventions.{u,v} F E) {G : Type g} [Group G] [TopologicalSpace G] {κ : Type w}
    (std : κ → Parabolic G) {ι : Type t},
    (∀ (M : Subgroup G) {W : Type z} (Δ : WeightData.{u,v} F E G W ι) (lam : ι → ℂ)
      (S : Set (LeviParabolic M)),
      {L : Subgroup G | IsRootLevi std M L}.Finite →
      ScalarAdditiveOn S (chamberDistance std M) (normalizingFactor std M C Δ lam)) ∧
    (∀ {D E' : Parabolic G} (x : Lift D E') {W W' : Type z}
      (Δ : WeightData.{u,v} F E G W ι) (Δ' : WeightData.{u,v} F E G W' ι) (e : W ≃ W')
      (lam : ι → ℂ) (Q Q' : LeviParabolic D.M) (Q₁ Q₁' : LeviParabolic E'.M),
      x.Transports Q Q₁ → x.Transports Q' Q₁' →
      (∀ L ∈ separatingLevis std D.M Q Q',
        Δ'.weights (conjugateSubgroup x.rep L) (conjugateSubgroup x.rep (Q.P ⊓ L)) =
            (Δ.weights L (Q.P ⊓ L)).map e.toEmbedding ∧
          ∀ β ∈ Δ.weights L (Q.P ⊓ L),
            Nonempty (WeilDeligneRepresentation.Equiv (Δ'.pair (e β)) (Δ.pair β)) ∧
              Δ'.exponent (e β) lam = Δ.exponent β lam) →
      normalizingFactor std E'.M C Δ' lam Q₁ Q₁' = normalizingFactor std D.M C Δ lam Q Q')

end Langlands.Endoscopy.GenericIntertwining
