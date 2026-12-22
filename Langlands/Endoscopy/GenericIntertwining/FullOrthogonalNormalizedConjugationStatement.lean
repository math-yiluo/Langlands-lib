import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalBlockValuation
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue
import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwistConjugation
import Langlands.Endoscopy.Classical.TitsEvenFullTopology

/-! # Conjugation of Arthur's normalized operators for the full orthogonal group `O_{2m+2}`

For the full isometry group `ClassicalTits.Even.fullPoints m d` (`O_{2m+2}`) of the quadratic
form of discriminant `d` over a p-adic field, Arthur's normalized same-Levi operators
`R_{Q'|Q}(π_z) = r_{Q'|Q}(z)⁻¹ J_{Q'|Q}(π_z)` on the parabolic decompositions `P(M)` of a
standard Levi subgroup `M`, taken at a parameter `z₀` by `SameLeviFamily.normalizedValue` and
extended by zero off `P(M) × P(M)`, are compatible with conjugation by a lift `x̃` lying in the
compact open subgroup of the compact picture, provided `x̃` is read in the split coordinates of
a square root of `d` as the Tits matrix of a signed permutation:
`L(x̃) ∘ R_{Q'|Q}(π_{z₀}) = R'_{x̃Q'x̃⁻¹|x̃Qx̃⁻¹}(xπ_{z₀}) ∘ L(x̃)`. The signed permutation may
change an odd number of signs, so `x̃` may lie outside `SO_{2m+2}`. Here `J` and `J'` are
meromorphic families realizing the same-Levi integrals for Arthur's measures
(`fullOrthogonalArthurMeasure`), and the normalizing factors of `xπ` are those of the
transported weight data.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open ClassicalTits.Even (fullPoints fullParabolic FullParabolicStatement fullFrame fullLevel
  stableFlag)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v w y

/-- Let `hf` be a proof of `FullParabolicStatement`, `F` a p-adic field with residue cardinality
`q_F`, `d ∈ Fˣ`, `G = fullPoints m d` (the full orthogonal group `O_{2m+2}`) with standard
parabolics `std e = fullParabolic hf F e`, and `s, t` standard flags with standard Levi subgroups
`M = (std s).M` and `M' = (std t).M`, `S = P(M)` and `S' = P(M')` their sets of parabolic
decompositions conjugate to standard ones, and `H = fullOrthogonalBlockValuation hf F s` the
block valuation of `M`, so that `π_z = π ⊗ q_F^{-⟨z, H(·)⟩}` (`unramifiedTwist`). Fix a
`ψ`-self-dual Haar measure `μF` on `F`, normalization conventions `C`, a field `L ⊇ F` of
characteristic zero containing a square root `ρ` of `d`, block characters
`wt : _ → Lattice (m + 1)` and weight-space pairs `pair` with continuity proofs `cont`.
Let `a` be a signed permutation and `x : Lift (std s) (std t)` a Weyl lift whose representative
`x̃` the frame `fullFrame m d ρ hρ` reads over `L` as the Tits matrix of `a` (of determinant `-1`
when `a` changes an odd number of signs), such that `a` carries the split central cocharacters
of `fullLevel s ρ` onto those of `fullLevel t ρ`. Let `K` be a compact open subgroup containing
`x̃` with `G = Q.P K` for every `Q ∈ S`, and `π` an irreducible admissible representation of
`M`. Let `J_z` be a family for `π_z` that is meromorphic on `S` in the compact picture of `K`
and realizes the same-Levi integrals for Arthur's measures `fullOrthogonalArthurMeasure F m d μF`
on `S`, and `J'_z` the same for the representations `x π_z` of `M'` on `S'`. Let
`r_z(Q, Q') = normalizingFactor std M C (frameWeightData (fullFrame m d ρ hρ) (fullLevel s ρ) wt pair cont) z Q Q'`
and let `r'_z` be the normalizing factors of `M'` at `fullLevel t ρ` for the transported data:
block characters `a ∘ wt`, pairs `pair ∘ (weightTransport a)⁻¹`. Then for every `z₀` the
normalized values `SameLeviFamily.normalizedValue K S π J r z₀` and
`SameLeviFamily.normalizedValue K S' (x π) J' r' z₀` are compatible with conjugation by `x`
(`SameLeviFamily.Conjugates`). -/
def FullOrthogonalNormalizedConjugationStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ)
    (s t : EvenOrthogonal.StandardFlag m d)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    {E : Extension F} (C : Conventions.{u,v} F E)
    (L : Type w) [Field L] [CharZero L] [Algebra F.Carrier L] (ρ : L)
    (hρ : ρ ^ 2 = algebraMap F.Carrier L d)
    (wt : Fin (SelfDualBlocks.shape
      (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells (stableFlag s)))).length →
        ClassicalTits.Lattice (m + 1))
    (pair : Weight (m + 1) → Pair.{u,v} F E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (a : Signed (m + 1))
    (x : Lift (fullParabolic hf F s)
      (fullParabolic hf F t))
    (K : Subgroup (fullPoints m d))
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (fullParabolic hf F s).M V)
    (J : ∀ z, SameLeviFamily (fullParabolic hf F s).M
      (unramifiedTwist π (fullOrthogonalBlockValuation hf F s)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
    (J' : ∀ z, SameLeviFamily (fullParabolic hf F t).M
      (x.act (unramifiedTwist π (fullOrthogonalBlockValuation hf F s)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)))
    (z₀ : Fin (SelfDualBlocks.shape
      (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells (stableFlag s)))).length → ℂ),
    (fullFrame m d ρ hρ).read x.rep = ClassicalTits.matrix .even L a →
    (∀ z, a.act z ∈ (fullLevel t ρ).splitCenter ↔ z ∈ (fullLevel s ρ).splitCenter) →
    IsCompact (K : Set (fullPoints m d)) →
    IsOpen (K : Set (fullPoints m d)) → x.rep ∈ K →
    (∀ Q ∈ parabolicsWithLevi (fun e => fullParabolic hf F e)
        (fullParabolic hf F s).M,
      ∀ g : fullPoints m d, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    Langlands.IsAdmissible π → π.IsIrreducible →
    letI : ∀ Q Q' : LeviParabolic (fullParabolic hf F s).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    letI : ∀ Q Q' : LeviParabolic (fullParabolic hf F t).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F s).M)
        (unramifiedTwist π (fullOrthogonalBlockValuation hf F s)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) J →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F s).M)
        (unramifiedTwist π (fullOrthogonalBlockValuation hf F s)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
        (fullOrthogonalArthurMeasure F m d μF) J →
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F t).M)
        (fun z => x.act (unramifiedTwist π (fullOrthogonalBlockValuation hf F s)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)) J' →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F t).M)
        (fun z => x.act (unramifiedTwist π (fullOrthogonalBlockValuation hf F s)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
        (fullOrthogonalArthurMeasure F m d μF) J' →
    let R := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun e => fullParabolic hf F e)
        (fullParabolic hf F s).M)
      (unramifiedTwist π (fullOrthogonalBlockValuation hf F s)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) J
      (fun z => normalizingFactor (fun e => fullParabolic hf F e)
        (fullParabolic hf F s).M C
        (frameWeightData (fullFrame m d ρ hρ) (fullLevel s ρ) wt pair cont) z) z₀
    let R' := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun e => fullParabolic hf F e)
        (fullParabolic hf F t).M)
      (fun z => x.act (unramifiedTwist π (fullOrthogonalBlockValuation hf F s)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)) J'
      (fun z => normalizingFactor (fun e => fullParabolic hf F e)
        (fullParabolic hf F t).M C
        (frameWeightData (fullFrame m d ρ hρ) (fullLevel t ρ) (fun i => a.act (wt i))
          (fun β => pair ((weightTransport a).symm β))
          (fun β => cont ((weightTransport a).symm β))) z) z₀
    SameLeviFamily.Conjugates x R R'

end Langlands.Endoscopy.GenericIntertwining
