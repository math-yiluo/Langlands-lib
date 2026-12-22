import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasure
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.GenericIntertwining.BlockValuation
import Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue
import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwistConjugation
import Langlands.Endoscopy.Classical.TitsSplitBC

/-! # Conjugation of Arthur's normalized operators for `Sp_{2n}` and `SO_{2n+1}`

For the matrix model `SplitBC.points b n F` of `Sp_{2n}` or `SO_{2n+1}` over a p-adic field,
Arthur's normalized same-Levi operators `R_{Q'|Q}(π_s) = r_{Q'|Q}(s)⁻¹ J_{Q'|Q}(π_s)` on the
parabolic decompositions `P(M)` of a standard Levi subgroup `M`, taken at a parameter `s₀` by
`SameLeviFamily.normalizedValue` and extended by zero off `P(M) × P(M)`, are compatible with
conjugation by a Tits lift `x̃` of a signed permutation lying in the compact open subgroup of
the compact picture: `L(x̃) ∘ R_{Q'|Q}(π_{s₀}) = R'_{x̃Q'x̃⁻¹|x̃Qx̃⁻¹}(xπ_{s₀}) ∘ L(x̃)`.
Here `J` and `J'` are meromorphic families realizing the same-Levi integrals for Arthur's
measures (`splitBCArthurMeasure`), and the normalizing factors of `xπ` are those of the
transported weight data.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

universe u v y

/-- Let `F` be a p-adic field with residue cardinality `q_F`, `G = SplitBC.points b n F`
(`Sp_{2n}` or `SO_{2n+1}`) with standard parabolics `std d`, and `c, c'` cuts with standard
Levi subgroups `M = (std c).M` and `M' = (std c').M`, `S = P(M)` and `S' = P(M')` their sets of
parabolic decompositions conjugate to standard ones, and `H = splitBCBlockValuation F b c` the
block valuation of `M`, so that `π_s = π ⊗ q_F^{-⟨s, H(·)⟩}` (`unramifiedTwist`). Fix a
`ψ`-self-dual Haar measure `μF` on `F`, normalization conventions `C`, block characters
`wt : _ → Lattice n` and weight-space pairs `pair` with continuity proofs `cont`.
Let `a` be a signed permutation and `x : Lift (std c) (std c')` a Weyl lift whose
representative `x̃` the frame `BC.frame F b n` reads as the Tits matrix of `a`, such that `a`
carries the split central cocharacters of `BC.level b c` onto those of `BC.level b c'`. Let
`K` be a compact open subgroup containing `x̃` with `G = Q.P K` for every `Q ∈ S`, and `π` an
irreducible admissible representation of `M`. Let `J_s` be a family for `π_s` that is
meromorphic on `S` in the compact picture of `K` and realizes the same-Levi integrals for
Arthur's measures `splitBCArthurMeasure F b n μF` on `S`, and `J'_s` the same for the
representations `x π_s` of `M'` on `S'`. Let
`r_s(Q, Q') = normalizingFactor std M C (frameWeightData (BC.frame F b n) (BC.level b c) wt pair cont) s Q Q'`
and let `r'_s` be the normalizing factors of `M'` for the transported data: block characters
`a ∘ wt`, pairs `pair ∘ (weightTransport a)⁻¹`. Then for every `s₀` the normalized values
`SameLeviFamily.normalizedValue K S π J r s₀` and
`SameLeviFamily.normalizedValue K S' (x π) J' r' s₀` are compatible with conjugation by `x`
(`SameLeviFamily.Conjugates`). -/
def SplitBCNormalizedConjugationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ)
    (c c' : EvenOrthogonal.Cuts n)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    {E : Extension F} (C : Conventions.{u,v} F E)
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length → ClassicalTits.Lattice n)
    (pair : Weight n → Pair.{u,v} F E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (a : Signed n)
    (x : Lift (SplitBC.standardParabolic (b := b) F c) (SplitBC.standardParabolic (b := b) F c'))
    (K : Subgroup (SplitBC.points b n F.Carrier))
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (SplitBC.standardParabolic (b := b) F c).M V)
    (J : ∀ s, SameLeviFamily (SplitBC.standardParabolic (b := b) F c).M
      (unramifiedTwist π (splitBCBlockValuation F b c)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s))
    (J' : ∀ s, SameLeviFamily (SplitBC.standardParabolic (b := b) F c').M
      (x.act (unramifiedTwist π (splitBCBlockValuation F b c)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s)))
    (s₀ : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length → ℂ),
    (BC.frame F b n).read x.rep = ClassicalTits.matrix (BC.kind b) F.Carrier a →
    (∀ z, a.act z ∈ (BC.level b c').splitCenter ↔ z ∈ (BC.level b c).splitCenter) →
    IsCompact (K : Set (SplitBC.points b n F.Carrier)) →
    IsOpen (K : Set (SplitBC.points b n F.Carrier)) → x.rep ∈ K →
    (∀ Q ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M,
      ∀ g : SplitBC.points b n F.Carrier, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    Langlands.IsAdmissible π → π.IsIrreducible →
    letI : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    letI : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c').M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c).M)
        (unramifiedTwist π (splitBCBlockValuation F b c)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) J →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c).M)
        (unramifiedTwist π (splitBCBlockValuation F b c)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
        (splitBCArthurMeasure F b n μF) J →
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c').M)
        (fun s => x.act (unramifiedTwist π (splitBCBlockValuation F b c)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s)) J' →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c').M)
        (fun s => x.act (unramifiedTwist π (splitBCBlockValuation F b c)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s))
        (splitBCArthurMeasure F b n μF) J' →
    let R := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M)
      (unramifiedTwist π (splitBCBlockValuation F b c)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) J
      (fun s => normalizingFactor (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M C
        (frameWeightData (BC.frame F b n) (BC.level b c) wt pair cont) s) s₀
    let R' := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c').M)
      (fun s => x.act (unramifiedTwist π (splitBCBlockValuation F b c)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s)) J'
      (fun s => normalizingFactor (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c').M C
        (frameWeightData (BC.frame F b n) (BC.level b c') (fun i => a.act (wt i))
          (fun β => pair ((weightTransport a).symm β))
          (fun β => cont ((weightTransport a).symm β))) s) s₀
    SameLeviFamily.Conjugates x R R'

end Langlands.Endoscopy.GenericIntertwining
