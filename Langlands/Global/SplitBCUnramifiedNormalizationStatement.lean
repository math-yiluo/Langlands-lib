import Langlands.Global.SplitBCUnramifiedConstant
import Langlands.Endoscopy.GenericIntertwining.SplitBCUnramifiedParameter
import Langlands.Correspondence.ArithmeticFactors
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData

/-!
# Arthur's normalizing factors at the unramified places of split `Sp_{2n}` and `SO_{2n+1}`

At a finite place `v` of a number field `K`, with `F_v = CompletionPadic.padicField v`, let `Q`,
`Q'` be the local chamber parabolics with Levi `M` of the chamber weights `e`, `e'` of the cuts
`c`. On the unramified vector of an unramified principal series with Satake parameter `t`, the
unnormalized intertwining integral over `(N_Q ∩ N_{Q'}) \ N_{Q'}` acts by the constant
`unramifiedConstant v μF he he' t` of Gindikin–Karpelevich. This module defines Arthur's
normalizing factor `r_{Q'|Q}` of the chamber parabolics (`chamberNormalizingFactor`) and states
that the two composites agree: `c_{Q'|Q}(t) c_{Q|Q'}(t) = r_{Q'|Q} r_{Q|Q'}` for the unramified
parameter of Satake parameter `t`. On the unramified vector this is the case `P'' = P` of
Arthur's identity (2.3.15) `R_{P''|P} = R_{P''|P'} R_{P'|P}` of the normalized operators
`R_{P'|P} = r_{P'|P}⁻¹ J_{P'|P}` at a place `v ≠ u`, namely `R_{P|P'} R_{P'|P} = 1`.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, (2.3.1)–(2.3.3), pp. 79–80, and (2.3.15),
p. 85 (Arthur derives (2.3.15) at the `p`-adic places from Whittaker models and Shahidi's
results); W. Casselman, *The unramified principal series of p-adic groups I*, Compos. Math. 40
(1980), Theorem 3.1.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.Global _root_.Langlands.Endoscopy
open _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open _root_.Langlands.Endoscopy.ClassicalTits
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne

variable {K : Type u} [Field K] [NumberField K] {b : SplitBC.Family} {n : ℕ}

section Local

variable {p : ℕ} [Fact p.Prime]

/-- **Arthur's normalizing factor of the chamber parabolics.** For chamber weights `e`, `e'` of
the cuts `c` and the local chamber parabolics `Q`, `Q'` of the labels `-e`, `-e'` over the
`p`-adic field `F`, the factor `r_{Q'|Q}(φ)` of `ArthurNormalization.normalizingFactor` at the
twist `λ = 0`, for the Levi datum `BC.level b c` and the Weil–Deligne pairs `pair` of the weights
of the parameter `φ` of `M`. The block characters `wt` only enter through the exponents
`blockExponent wt β λ`, which vanish at `λ = 0`. -/
def chamberNormalizingFactor (F : PadicField.{u} p)
    (C : ArthurNormalization.Conventions.{u,w} F (Correspondence.baseExtension F))
    {c : EvenOrthogonal.Cuts n} {e e' : SplitBC.Index b n → ℤ}
    (he : IsChamberWeight K b n c e) (he' : IsChamberWeight K b n c e')
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length → ClassicalTits.Lattice n)
    (pair : Weight n → Pair.{u,w} F (Correspondence.baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous) : ℂ :=
  ArthurNormalization.normalizingFactor (fun d => SplitBC.standardParabolic (b := b) F d)
    (localLevi b F c) C
    (ArthurNormalization.frameWeightData (BC.frame F b n) (BC.level b c) wt pair cont) 0
    (localChamberParabolic F he) (localChamberParabolic F he')

end Local

/-- **Arthur's (2.3.15) for `P'' = P` on the unramified vector, split `B` and `C` families.**
Let `K` be a number
field, `G = splitBC K b n`, `c` cuts of `n` and `e`, `e'` chamber weights of `c`. Let `v` be a
finite place, `F_v = CompletionPadic.padicField v`, `ψ` a nontrivial additive character of `F_v`
with self-dual Haar measure `μF`, and `C` conventions for the local factors over `F_v` whose
additive character is `ψ` (`Correspondence.IsBaseCharacter`). Let `t ∈ (ℂˣ)^n` be such that
`χ_t(α^∨(ϖ)) ≠ 1` for the roots `α` of `N_{Q'} ∩ N̄_Q` and of `N_Q ∩ N̄_{Q'}`, and let `pair` be
Weil–Deligne pairs that are the block pairs (`ArthurNormalization.BlockPairs`) of the unramified
parameter `SplitBC.unramifiedLeviParameter F_v b c t` of `M`. Then
`c_{Q'|Q}(t) · c_{Q|Q'}(t) = r_{Q'|Q} · r_{Q|Q'}`, with `c = unramifiedConstant` and
`r = chamberNormalizingFactor`. -/
def SplitBCUnramifiedNormalizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (b : SplitBC.Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (e e' : SplitBC.Index b n → ℤ)
    (he : IsChamberWeight K b n c e) (he' : IsChamberWeight K b n c e') (v : FinitePlace K)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter (CompletionPadic.padicField v).Carrier _
      (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology)
    (μF : LocalFactor.PadicAbelian.SelfDualHaar
      (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)) ψ)
    (C : ArthurNormalization.Conventions.{u,w} (CompletionPadic.padicField v)
      (Correspondence.baseExtension (CompletionPadic.padicField v))),
    Correspondence.IsBaseCharacter (CompletionPadic.padicField v) ψ C.ψ →
  ∀ (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length → ClassicalTits.Lattice n)
    (t : Fin n → ℂˣ),
    (∀ q ∈ localMovingRoots (CompletionPadic.padicField v) he he', corootValue b n t q.val ≠ 1) →
    (∀ q ∈ localMovingRoots (CompletionPadic.padicField v) he' he, corootValue b n t q.val ≠ 1) →
  ∀ (pair : Weight n → Pair.{u,w} (CompletionPadic.padicField v)
      (Correspondence.baseExtension (CompletionPadic.padicField v)))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous),
    ArthurNormalization.BlockPairs (BC.level b c)
      (SplitBC.unramifiedLeviParameter (CompletionPadic.padicField v) b c t) pair →
    unramifiedConstant v μF he he' t * unramifiedConstant v μF he' he t =
      chamberNormalizingFactor (CompletionPadic.padicField v) C he he' wt pair cont *
        chamberNormalizingFactor (CompletionPadic.padicField v) C he' he wt pair cont

end Langlands.Global.ClassicalMatrixModel
