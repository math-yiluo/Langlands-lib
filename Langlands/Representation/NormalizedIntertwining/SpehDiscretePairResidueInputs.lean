import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairInputs

/-!
# Inputs for the vanishing residue in MW Lemma I.6.2 (i)

Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.6.2, proof of (i), printed
pp. 619–621. For the operator `N(σ, (J, J'), ·)` of a Speh block `J` of length `k + 1` for `δ`
and a square-integrable block `J'` for `δ'`, at a point `s` of `IsSpehDiscretePairPoint … k s`:

* `SpehDiscretePairOffPoleHolomorphyStatement`: unless `1 ≤ k ≤ min(ℓ, ℓ')` (`ℓ`, `ℓ'` the
  lengths of the segments of `δ`, `δ'`), the operator is holomorphic at `s` (MW p. 620, first
  sentence, from steps (2)–(4); for `k = 0`, MW Lemma I.4);
* `SpehDiscretePairResidueImageStatement`: if `1 ≤ k ≤ min(ℓ, ℓ')`, the residue at `s`, after
  an injection of the target, factors through `d × d' × J(δ, -a, 0)` (`a = k - 1`, twisted),
  described by `IsSpehDiscretePairResidueImage` (MW p. 620, diagram (1) and Lemma I.6.1);
* `SpehDiscretePairResidueHomVanishingStatement`: every intertwining map from `I((J, J'), s)`
  to that representation is zero (MW (5), proved on pp. 620–621 by (6)–(8)).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW's `d × d' × J(δ, -a, 0)` (§I.6.2, printed p. 620) at the point `s`, twisted by
`|det|^c`, `c = s_0 + (a + 1)/2`: `I(K, u)` for blocks `K` of the shape `B` and the parameter
`u`. With `ℓ = Δ.length`, `ℓ' = Δ'.length` and `Δ.base` the beginning `ρ[-t]` of the segment
of `δ`:

* `d'` is the segment head of the union segment `Δu`, beginning `Δ.base` twisted by
  `-(a + 1)` and of length `max ℓ ℓ' + a + 1` (MW's `[ρ[-t-a-1], ρ[t'+|t-t'|]]`);
* `d` is the segment head of the intersection segment `Δi`, beginning `Δ.base` twisted by
  `ℓ - ℓ'` if `ℓ ≥ ℓ'` and by `0` otherwise, and of length `min ℓ ℓ' - (a + 1)` (MW's
  `[ρ[-t'+|t-t'|], ρ[t-a-1]]`); it is omitted when this length is `0`;
* `J(δ, -a, 0)` is `S[-a/2]` for a Speh block `S` for `(δ, a)`.

So either `min ℓ ℓ' = a + 1` and `(K, u) = ((d', S), (c, c - a/2))`, or
`a + 1 < min ℓ ℓ'` and `(K, u) = ((d, d', S), (c, c, c - a/2))`. -/
def IsSpehDiscretePairResidueImage {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (hn : 0 < n)
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (Δ Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (a : ℕ) (s : Fin 2 → ℂ)
    {N : ℕ} (B : BlockShape N) (K : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (u : Fin B.length → ℂ) : Prop :=
  let c : ℂ := s 0 + ((a : ℂ) + 1) / 2
  let Δu : F.canonicalTopologicalData.Segment.{max uF uV, uF} :=
    { base := Δ.base.twist (-((a : ℝ) + 1))
      length := max Δ.length Δ'.length + (a + 1)
      length_pos := Nat.add_pos_right _ a.succ_pos }
  (min Δ.length Δ'.length = a + 1 ∧ ∃ hB : B.length = 2,
    (∃ h : B.size ⟨0, by omega⟩ = Δu.degree,
      F.canonicalTopologicalData.IsSegmentHead Δu (h ▸ K ⟨0, by omega⟩)) ∧
    (∃ h : B.size ⟨1, by omega⟩ = (a + 1) * n,
      IsSpehBlock F ψ ν hn δ a (h ▸ K ⟨1, by omega⟩)) ∧
    u ⟨0, by omega⟩ = c ∧ u ⟨1, by omega⟩ = c - (a : ℂ) / 2) ∨
  (∃ hlt : a + 1 < min Δ.length Δ'.length, ∃ hB : B.length = 3,
    let Δi : F.canonicalTopologicalData.Segment.{max uF uV, uF} :=
      { base := Δ.base.twist ((Δ.length - Δ'.length : ℕ) : ℝ)
        length := min Δ.length Δ'.length - (a + 1)
        length_pos := Nat.sub_pos_of_lt hlt }
    (∃ h : B.size ⟨0, by omega⟩ = Δi.degree,
      F.canonicalTopologicalData.IsSegmentHead Δi (h ▸ K ⟨0, by omega⟩)) ∧
    (∃ h : B.size ⟨1, by omega⟩ = Δu.degree,
      F.canonicalTopologicalData.IsSegmentHead Δu (h ▸ K ⟨1, by omega⟩)) ∧
    (∃ h : B.size ⟨2, by omega⟩ = (a + 1) * n,
      IsSpehBlock F ψ ν hn δ a (h ▸ K ⟨2, by omega⟩)) ∧
    u ⟨0, by omega⟩ = c ∧ u ⟨1, by omega⟩ = c ∧ u ⟨2, by omega⟩ = c - (a : ℂ) / 2)

/-- MW §I.6.2, proof of (i), printed p. 620, first sentence ("Si ces conditions ne sont pas
vérifiées, (2), (3) et (4) impliquent l'holomorphie de A(s), donc celle de
N(σ, π_{a+1}, s)"), together with the start of the induction, MW Lemma I.4, for `k = 0`. With
the data and hypotheses of `SpehDiscretePairResidueStatement`, if the pole condition
`1 ≤ k ≤ min(Δ.length, Δ'.length)` of MW's step (4) fails, then `N(σ, (J, J'), ·)` is
holomorphic at `s`. -/
def SpehDiscretePairOffPoleHolomorphyStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)),
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation) →
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ'.representation ∧ IsUnitarizable δ'.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ'.representation) →
    ∀ (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
      (ρ : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank)),
      (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ) →
    ∀ (Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n')
      (ρ' : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank)),
      (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ' →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ'.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ' (hΔ'.symm ▸ δ') →
    ∀ (k : ℕ)
      (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k + 1) * n) ((0 + 1) * n')
          (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn'))),
      IsSpehBlock F ψ ν hn δ k (J 0) →
      IsSpehBlock F ψ ν hn' δ' 0 (J 1) →
      SpehDiscretePairHolomorphicBelow.{uF, uV} F ψ ν hn hn' δ δ' Δ Δ' ρ ρ' k →
    ∀ s : Fin 2 → ℂ, IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k s →
      ¬ (1 ≤ k ∧ k ≤ min Δ.length Δ'.length) →
      IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J s

/-- MW §I.6.2, proof of (i), printed p. 620: the residue factors through
`d × d' × J(δ, -a, 0)`. With the data and hypotheses of `SpehDiscretePairResidueStatement`,
let `k = a + 1 ≤ min(Δ.length, Δ'.length)` (the pole condition of MW's step (4)). Then there
are blocks `K` of a shape `B` and a parameter `u` with `IsSpehDiscretePairResidueImage … a s B K u`,
a smooth representation `X`, an injective intertwining map `ι : I((J', J), σs) → X` and
intertwining maps `j : I(K, u) → X`, `g : I((J, J'), s) → I(K, u)` with
`ι ∘ Q(s) = j ∘ g`; here `Q(s)` is the residue of `N(σ, (J, J'), ·)` at `s` along the hyperplane
`s'_0 - s'_1 = s_0 - s_1` up to the factor `log q`. In MW, `ι` comes from the embedding
`i : J(δ, -a-1, 0) ↪ δ[-a-1] × J(δ, -a, -1) × δ`, `j` is the inclusion of the image of
`D ∘ C(0)` and `g` is induced by `D ∘ C(0) ∘ B(0)` through the surjection `p`. -/
def SpehDiscretePairResidueImageStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)),
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation) →
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ'.representation ∧ IsUnitarizable δ'.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ'.representation) →
    ∀ (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
      (ρ : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank)),
      (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ) →
    ∀ (Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n')
      (ρ' : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank)),
      (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ' →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ'.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ' (hΔ'.symm ▸ δ') →
    ∀ (k : ℕ)
      (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k + 1) * n) ((0 + 1) * n')
          (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn'))),
      IsSpehBlock F ψ ν hn δ k (J 0) →
      IsSpehBlock F ψ ν hn' δ' 0 (J 1) →
      SpehDiscretePairHolomorphicBelow.{uF, uV} F ψ ν hn hn' δ δ' Δ Δ' ρ ρ' k →
    ∀ s : Fin 2 → ℂ, IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k s →
    ∀ a : ℕ, k = a + 1 → a + 1 ≤ min Δ.length Δ'.length →
      let σ : Equiv.Perm (Fin (Shahidi.twoBlocks ((k + 1) * n) ((0 + 1) * n')
        (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn')).length) :=
        Equiv.swap 0 1
      ∀ P₀ Q : RationalFamily J (permutedBlocks σ J) id (permutedParameter σ),
        IsNormalizedPresentation F ψ ν σ J P₀ → Q.IsRegularAt s →
        (∀ s' : Fin 2 → ℂ, P₀.denAt s' • Q.num s' =
          (Q.denAt s' * (1 - RankinSelberg.spectralPoint
            F.canonicalTopologicalData.residueCardinality ((s' 0 - s' 1) - (s 0 - s 1)))) •
            P₀.num s') →
        ∃ (B : BlockShape ((k + 1) * n + (0 + 1) * n'))
          (K : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (u : Fin B.length → ℂ),
          IsSpehDiscretePairResidueImage.{uF, uV} F ψ ν hn δ Δ Δ' a s B K u ∧
          letI := F.canonicalTopologicalData.topology
          ∃ (X : SmoothRep.{0, uF, max uF uV} ℂ
              (GeneralLinear ((k + 1) * n + (0 + 1) * n') F.Carrier))
            (ι : (induced F.canonicalTopologicalData _ (permutedBlocks σ J)
              (permutedParameter σ s)).representation.IntertwiningMap X.representation)
            (j : (induced F.canonicalTopologicalData B K u).representation.IntertwiningMap
              X.representation)
            (g : (induced F.canonicalTopologicalData _ J s).representation.IntertwiningMap
              (induced F.canonicalTopologicalData B K u).representation),
            Function.Injective ι ∧ ι.comp (Q.value s) = j.comp g

/-- MW §I.6.2, proof of (i), printed pp. 620–621, assertion (5):
`Hom_G(J(δ, -a-1, 0) × δ'', d × d' × J(δ, -a, 0)) = 0`. With the data of
`SpehDiscretePairResidueStatement` (without the induction hypothesis), let
`k = a + 1 ≤ min(Δ.length, Δ'.length)`. Then every intertwining map
`I((J, J'), s) → I(K, u)` vanishes, for all blocks `K` of a shape `B` and parameters `u` with
`IsSpehDiscretePairResidueImage … a s B K u`. -/
def SpehDiscretePairResidueHomVanishingStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (δ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)),
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation) →
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible δ'.representation ∧ IsUnitarizable δ'.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ'.representation) →
    ∀ (Δ : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ : Δ.degree = n)
      (ρ : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank)),
      (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ (hΔ.symm ▸ δ) →
    ∀ (Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (hΔ' : Δ'.degree = n')
      (ρ' : letI := F.canonicalTopologicalData.topology
        SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank)),
      (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ' →
      (letI := F.canonicalTopologicalData.topology; IsUnitarizable ρ'.obj.representation) →
      F.canonicalTopologicalData.IsSegmentHead Δ' (hΔ'.symm ▸ δ') →
    ∀ (k : ℕ)
      (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k + 1) * n) ((0 + 1) * n')
          (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn'))),
      IsSpehBlock F ψ ν hn δ k (J 0) →
      IsSpehBlock F ψ ν hn' δ' 0 (J 1) →
    ∀ s : Fin 2 → ℂ, IsSpehDiscretePairPoint.{uF, uV} F Δ Δ' ρ ρ' k s →
    ∀ a : ℕ, k = a + 1 → a + 1 ≤ min Δ.length Δ'.length →
    ∀ (B : BlockShape ((k + 1) * n + (0 + 1) * n'))
      (K : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (u : Fin B.length → ℂ),
      IsSpehDiscretePairResidueImage.{uF, uV} F ψ ν hn δ Δ Δ' a s B K u →
      letI := F.canonicalTopologicalData.topology
      ∀ g : (induced F.canonicalTopologicalData _ J s).representation.IntertwiningMap
          (induced F.canonicalTopologicalData B K u).representation,
        g = 0

end Langlands.NormalizedIntertwining
