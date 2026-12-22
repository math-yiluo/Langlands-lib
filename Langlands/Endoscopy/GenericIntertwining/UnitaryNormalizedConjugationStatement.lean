import Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasure
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData
import Langlands.Endoscopy.GenericIntertwining.BlockValuation
import Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue
import Langlands.Endoscopy.Classical.TitsUnitary

/-! # Conjugation of Arthur's normalized operators for quasi-split unitary groups

For the matrix model `QuasiSplitUnitary.points F E b n` of the quasi-split unitary group of a
quadratic extension `E/F` of p-adic fields, Arthur's normalized same-Levi operators
`R_{Q'|Q}(π_s) = r_{Q'|Q}(s)⁻¹ J_{Q'|Q}(π_s)` on the parabolic decompositions `P(M)` of a
standard Levi subgroup `M`, taken at a parameter `s₀` by `SameLeviFamily.normalizedValue` and
extended by zero off `P(M) × P(M)`, are compatible with conjugation by a Tits lift `x̃` of a
permutation lying in the compact open subgroup of the compact picture:
`L(x̃) ∘ R_{Q'|Q}(π_{s₀}) = R'_{x̃Q'x̃⁻¹|x̃Qx̃⁻¹}(xπ_{s₀}) ∘ L(x̃)`.
Here `J` and `J'` are meromorphic families realizing the same-Levi integrals for Arthur's
measures (`unitaryArthurMeasure`), and the normalizing factors of `xπ` are those of the
transported weight data.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v w y

/-- Let `E/F` be a quadratic extension of p-adic fields, `q_E` the residue cardinality of `E`,
`G = QuasiSplitUnitary.points F E b n` with standard parabolics `std d`, and `c, c'` cuts with
standard Levi subgroups `M = (std c).M` and `M' = (std c').M`, `S = P(M)` and `S' = P(M')`
their sets of parabolic decompositions conjugate to standard ones, and
`H = unitaryBlockValuation F E b c` the block valuation of `M`, so that
`π_s = π ⊗ q_E^{-⟨s, H(·)⟩}` (`unramifiedTwist`). Fix a `ψ`-self-dual Haar measure `μF` on
`F`, normalization conventions `C`, block characters `wt : _ → Lattice (size b n)` and
weight-space pairs `pair` with continuity proofs `cont`. Let `a` be a signed permutation of
the `size b n` absolute coordinates without sign changes (`a.valid .linear`) and
`x : Lift (std c) (std c')` a Weyl lift whose representative `x̃` the frame
`ClassicalTits.Unitary.frame F E b n` reads as the type `A` Tits matrix of `a`, such that `a`
carries the split central cocharacters of `Unitary.level b c` onto those of
`Unitary.level b c'`. Let `K` be a compact open subgroup containing `x̃` with `G = Q.P K` for
every `Q ∈ S`, and `π` an irreducible admissible representation of `M`. Let `J_s` be a family
for `π_s` that is meromorphic on `S` in the compact picture of `K` and realizes the same-Levi
integrals for Arthur's measures `unitaryArthurMeasure F E b n μF` on `S`, and `J'_s` the same
for the representations `x π_s` of `M'` on `S'`. Let
`r_s(Q, Q') = normalizingFactor std M C (frameWeightData (Unitary.frame F E b n) (Unitary.level b c) wt pair cont) s Q Q'`
and let `r'_s` be the normalizing factors of `M'` for the transported data: block characters
`a ∘ wt`, pairs `pair ∘ (weightTransport a)⁻¹`. Then for every `s₀` the normalized values
`SameLeviFamily.normalizedValue K S π J r s₀` and
`SameLeviFamily.normalizedValue K S' (x π) J' r' s₀` are compatible with conjugation by `x`
(`SameLeviFamily.Conjugates`). -/
def UnitaryNormalizedConjugationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{w} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ)
    (c c' : EvenOrthogonal.Cuts n)
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    {Ω : Extension F} (C : Conventions.{u,v} F Ω)
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length →
      ClassicalTits.Lattice (SplitBC.size b n))
    (pair : Weight (SplitBC.size b n) → Pair.{u,v} F Ω)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (a : Signed (SplitBC.size b n))
    (x : Lift (QuasiSplitUnitary.standardParabolic F E b c)
      (QuasiSplitUnitary.standardParabolic F E b c'))
    (K : Subgroup (QuasiSplitUnitary.points F E b n))
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (QuasiSplitUnitary.standardParabolic F E b c).M V)
    (J : ∀ s, SameLeviFamily (QuasiSplitUnitary.standardParabolic F E b c).M
      (unramifiedTwist π (unitaryBlockValuation F E b c)
        ((PadicField.canonicalTopologicalData E).residueCardinality : ℝ) s))
    (J' : ∀ s, SameLeviFamily (QuasiSplitUnitary.standardParabolic F E b c').M
      (x.act (unramifiedTwist π (unitaryBlockValuation F E b c)
        ((PadicField.canonicalTopologicalData E).residueCardinality : ℝ) s)))
    (s₀ : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length → ℂ),
    a.valid .linear →
    (ClassicalTits.Unitary.frame F E b n).read x.rep = ClassicalTits.matrix .linear E.Carrier a →
    (∀ z, a.act z ∈ (ClassicalTits.Unitary.level b c').splitCenter ↔
      z ∈ (ClassicalTits.Unitary.level b c).splitCenter) →
    IsCompact (K : Set (QuasiSplitUnitary.points F E b n)) →
    IsOpen (K : Set (QuasiSplitUnitary.points F E b n)) → x.rep ∈ K →
    (∀ Q ∈ parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
        (QuasiSplitUnitary.standardParabolic F E b c).M,
      ∀ g : QuasiSplitUnitary.points F E b n, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    Langlands.IsAdmissible π → π.IsIrreducible →
    letI : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E b c).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    letI : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E b c').M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
          (QuasiSplitUnitary.standardParabolic F E b c).M)
        (unramifiedTwist π (unitaryBlockValuation F E b c)
          ((PadicField.canonicalTopologicalData E).residueCardinality : ℝ)) J →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
          (QuasiSplitUnitary.standardParabolic F E b c).M)
        (unramifiedTwist π (unitaryBlockValuation F E b c)
          ((PadicField.canonicalTopologicalData E).residueCardinality : ℝ))
        (unitaryArthurMeasure F E b n μF) J →
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
          (QuasiSplitUnitary.standardParabolic F E b c').M)
        (fun s => x.act (unramifiedTwist π (unitaryBlockValuation F E b c)
          ((PadicField.canonicalTopologicalData E).residueCardinality : ℝ) s)) J' →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
          (QuasiSplitUnitary.standardParabolic F E b c').M)
        (fun s => x.act (unramifiedTwist π (unitaryBlockValuation F E b c)
          ((PadicField.canonicalTopologicalData E).residueCardinality : ℝ) s))
        (unitaryArthurMeasure F E b n μF) J' →
    let R := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
        (QuasiSplitUnitary.standardParabolic F E b c).M)
      (unramifiedTwist π (unitaryBlockValuation F E b c)
        ((PadicField.canonicalTopologicalData E).residueCardinality : ℝ)) J
      (fun s => normalizingFactor (fun d => QuasiSplitUnitary.standardParabolic F E b d)
        (QuasiSplitUnitary.standardParabolic F E b c).M C
        (frameWeightData (ClassicalTits.Unitary.frame F E b n) (ClassicalTits.Unitary.level b c)
          wt pair cont) s) s₀
    let R' := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
        (QuasiSplitUnitary.standardParabolic F E b c').M)
      (fun s => x.act (unramifiedTwist π (unitaryBlockValuation F E b c)
        ((PadicField.canonicalTopologicalData E).residueCardinality : ℝ) s)) J'
      (fun s => normalizingFactor (fun d => QuasiSplitUnitary.standardParabolic F E b d)
        (QuasiSplitUnitary.standardParabolic F E b c').M C
        (frameWeightData (ClassicalTits.Unitary.frame F E b n) (ClassicalTits.Unitary.level b c')
          (fun i => a.act (wt i))
          (fun β => pair ((weightTransport a).symm β))
          (fun β => cont ((weightTransport a).symm β))) s) s₀
    SameLeviFamily.Conjugates x R R'

end Langlands.Endoscopy.GenericIntertwining
