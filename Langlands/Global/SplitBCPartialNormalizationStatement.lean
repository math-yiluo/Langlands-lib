import Langlands.Global.SplitBCInducedSlice
import Langlands.Global.SplitBCGenericParameter
import Langlands.Global.SplitBCUnramifiedNormalizationStatement
import Langlands.Global.AdelicIntertwiningCocycleStatement
import Langlands.Automorphic.CuspidalWhittaker.AdelicCharacter
import Langlands.Analysis.Meromorphic.LinearCoordinates

/-!
# Partial Euler products of Arthur's normalizing factors for split `Sp_{2n}` and `SO_{2n+1}`

Let `G = splitBC K b n` over a number field `K`, `c` cuts with standard Levi
`M = GL_{n_1} × ⋯ × GL_{n_r} × G_-`, and `π̇ = Π̇_1 ⊗ ⋯ ⊗ Π̇_r ⊗ π̇_-` an automorphic representation
of `M(𝔸_K)` that is unramified at every finite place `v ≠ u`. This module states, without proof,
that the products over the finite places `v ≠ u` of Arthur's local normalizing factors
`r_{P'|P}(π̇_{v,λ})` and `r_{P|P'}(π̇_{v,λ})` converge for `Re λ` sufficiently regular and extend
to meromorphic functions of `λ`, the input from the global theory of `L`-functions in Arthur's
proof of Proposition 2.3.1 (§2.3, pp. 85–86).

The Satake parameter of `π̇_{v,λ}` is assembled from those of the `Π̇_k` and of `π̇_-` and
twisted by `λ` (`twistedSatakeParameter`). Its coordinates use geometric Frobenius.
Since `BlockPairs` dualizes the geometric pair, the forward product evaluates
`chamberNormalizingFactor` with the chambers exchanged, and conversely for the reverse.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.GroupScheme _root_.Langlands.Automorphic.GroupSchemeFunctions
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Endoscopy.SplitBC.LeviBlocks
open _root_.Langlands.Global _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Global.PositiveRealTorus
open _root_.Langlands.Analysis.Meromorphic
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open _root_.Langlands.Endoscopy.ClassicalTits

local instance partialNormalizationGeneralLinearIsAffine (K : Type u) [Field K] (m : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of K)

local instance partialNormalizationGeneralLinearSmooth (K : Type u) [Field K] (m : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin m) (CommRingCat.of K)

variable {K : Type u} [Field K] [NumberField K] {b : SplitBC.Family} {n : ℕ}

section Satake

variable (b) {c : EvenOrthogonal.Cuts n}

/-- The Satake parameter `t ∈ (ℂˣ)^n` of an unramified representation of the standard Levi
`M = GL_{n_1} × ⋯ × GL_{n_r} × G_-` with Satake parameters `s k ∈ (ℂˣ)^{n_k}` on the blocks and
`tm ∈ (ℂˣ)^{n - c.last}` on `G_-`: the coordinate `t i` belongs to the row `i` of the matrix
model, which is a cell `(k, j)` of the block `k` (value `s k j`) or a row of `G_-` (value the
corresponding entry of `tm`), read through the Levi coordinates `cellEquiv c`. -/
def leviSatakeParameter (s : ∀ k : c.ends, Fin (c.width k) → ℂˣ) (tm : Fin (n - c.last) → ℂˣ)
    (i : Fin n) : ℂˣ :=
  match (cellEquiv (b := b) c).symm (torusIndex b n i) with
  | .inl x => s x.1 x.2
  | .inr (.inl x) => if h : x.val < n - c.last then tm ⟨x.val, h⟩ else 1
  | .inr (.inr x) => (s x.1 x.2)⁻¹

/-- The diagonal matrix with the unit `a` at the position `j` and `1` elsewhere. -/
def coweightMatrix {R : Type*} [CommRing R] {m : ℕ} (j : Fin m) (a : Rˣ) : GL (Fin m) R :=
  Units.map (Matrix.diagonalRingHom (Fin m) R).toMonoidHom (MulEquiv.piUnits.symm (Pi.mulSingle j a))

/-- The family of blocks that is `1` except at the block `k`, where it is the element of
`GL_{n_k}(𝔸_K)` with component `diag(1, …, ϖ, …, 1)` (`ϖ` at the position `j`) at the finite
place `v` and `1` at the other places. -/
def blockCoweightPoint (v : FinitePlace K) (ϖ : (v.adicCompletion K)ˣ) (k : c.ends)
    (j : Fin (c.width k)) :
    ∀ k' : c.ends,
      AdelicGroupPoints K (GeneralLinear.groupScheme (Fin (c.width k')) (CommRingCat.of K)) :=
  Pi.mulSingle k (GeneralLinearCuspidalData.placeInclusion K (c.width k) v (coweightMatrix j ϖ))

variable {e : SplitBC.Index b n → ℤ}

/-- **The Satake parameter twisted by `λ`.** For `λ ∈ X^*(P) ⊗ ℂ`, `P` the block parabolic of the
chamber weight `e`, a uniformizer `ϖ` of `K_v` and a Satake parameter `t` of `M` at `v`, the
parameter of `π_v ⊗ (m ↦ m^λ)`: the coordinate `i` in the cell `(k, j)` of a block is multiplied
by `ι(a)^λ` (`parameterPower`), `a` the block point `blockCoweightPoint v ϖ k j`; the coordinates
of `G_-` are unchanged (the rational characters of `M` are trivial on `G_-`). -/
def twistedSatakeParameter (he : IsChamberWeight K b n c e) (v : FinitePlace K)
    (ϖ : (v.adicCompletion K)ˣ) (lam : ComplexCharacterParameter K (chamberParabolic K b n e))
    (t : Fin n → ℂˣ) (i : Fin n) : ℂˣ :=
  match (cellEquiv (b := b) c).symm (torusIndex b n i) with
  | .inl x => t i * parameterCharacter K (chamberParabolic K b n e) lam
      (chamberLeviPoint he (blockCoweightPoint v ϖ x.1 x.2, 1))
  | .inr _ => t i

end Satake

/-- **Unramified cuspidal data on the standard Levi.** For data `D` of the cuspidal spectra of
the `GL_m`, submodules `Pi k` of the cuspidal spectra of the blocks `GL_{n_k}`, a submodule `Pm`
of `L²` of the positive-central rational quotient of `G_- = splitBC K b (n - c.last)`, a finite
place `u` and Satake parameters `s v k`, `tm v`:

1. every `Pi k` is an irreducible summand of the cuspidal spectrum of `GL_{n_k}`;
2. at every finite place `v ≠ u`, `Pi k` has spherical Hecke eigencharacter
   `generalLinearSatakeCharacter v (s v k)` for `GL_{n_k}(𝒪_v)` and the upper triangular Borel
   subgroup, and `Pm` has spherical Hecke eigencharacter `satakeCharacter v (tm v)` for
   `integralSubgroup K b (n - c.last) v` and `placeBorel`. -/
def IsUnramifiedLeviDatum (c : EvenOrthogonal.Cuts n) (u : FinitePlace K)
    (D : ∀ m : ℕ, GeneralLinearCuspidalData K m) (Pi : ∀ k : c.ends, Submodule ℂ (D (c.width k)).space)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ splitBC K b (n - c.last))
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (splitBC K b (n - c.last)))).IsMulRightInvariant]
    (Pm : Submodule ℂ (QuotientL2 K (splitBC K b (n - c.last)) T i
      (positiveRationalQuotientHaarMeasure K (splitBC K b (n - c.last)) T i)))
    (s : ∀ (_ : FinitePlace K) (k : c.ends), Fin (c.width k) → ℂˣ)
    (tm : FinitePlace K → Fin (n - c.last) → ℂˣ) : Prop :=
  let νQ := positiveRationalQuotientHaarMeasure K (splitBC K b (n - c.last)) T i
  let R := quotientL2RightAction K (splitBC K b (n - c.last)) T i νQ
    (haarQuotientMeasureRightInvariant K (splitBC K b (n - c.last)) T i hi I e hc)
  (∀ k, (D (c.width k)).IsIrreducibleSummand (Pi k)) ∧
    ∀ v : FinitePlace K, v ≠ u →
      (∀ k, HasSphericalEigencharacter
        (fun g x => (D (c.width k)).action
          (GeneralLinearCuspidalData.placeInclusion K (c.width k) v g) x)
        (FiniteAdelicGL.localIntegral K (c.width k) v).toSubgroup
        (GeneralLinear.upperTriangularSubgroup (c.width k) (v.adicCompletion K))
        (generalLinearSatakeCharacter v (s v k)) (Pi k : Set (D (c.width k)).space)) ∧
      HasSphericalEigencharacter
        (fun g x => R (ofPlace K (splitBC K b (n - c.last)) (.inr v) g) x)
        (integralSubgroup K b (n - c.last) v) (placeBorel K b (n - c.last) v)
        (satakeCharacter K b (n - c.last) v (tm v))
        (Pm : Set (QuotientL2 K (splitBC K b (n - c.last)) T i νQ))

/-- **Partial Euler products of Arthur's normalizing factors, split `B` and `C` families.**
Let `G = splitBC K b n`, `c` cuts of `n` with standard Levi `M = GL_{n_1} × ⋯ × GL_{n_r} × G_-`,
`e`, `e'` chamber weights of `c` with block parabolics `P`, `P'` (root presentations `r`, `r'`),
and `u` a finite place. Let `Π̇_k` be cuspidal summands of the blocks and `P_-` a submodule of
`L²` of `G_-` with a generic global parameter `Pc` away from `u`, unramified away from `u` with
Satake parameters `s v k` and `tm v` (`IsUnramifiedLeviDatum`). Let `ϖ v` be uniformizers, `ψ v`
the local components of the Library's global additive character, `C v` conventions with
additive character `ψ v`, and `pair v λ` the block pairs of the unramified parameter of
`π̇_{v,λ}` (Satake parameter `twistedSatakeParameter` of `leviSatakeParameter (s v) (tm v)`) at
every `v ≠ u`. Then there are functions `f`, `f'` of `λ ∈ X^*(P) ⊗ ℂ`, meromorphic with domains
of holomorphy `Df`, `Df'`, and `R` such that

1. `∏_{v ≠ u} r_{P'|P}(π̇_{v,λ})` converges to `f λ` (`HasProd`) when `λ` is `R`-regular for `P`;
2. `∏_{v ≠ u} r_{P|P'}(π̇_{v,λ})` converges to `f' λ` when the transport `λ'` of `λ` to
   `X^*(P') ⊗ ℂ` is `R`-regular for `P'`.

For geometric Satake inputs the forward local factor `r_{P'|P}` uses
`chamberNormalizingFactor (CompletionPadic.padicField v) (C v) he' he wt (pair v λ)`
with the continuity witness. The opposite weight compensates for the dual in
`artinFactorPair`. -/
def SplitBCPartialNormalizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (b : SplitBC.Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (e e' : SplitBC.Index b n → ℤ)
    (he : IsChamberWeight K b n c e) (he' : IsChamberWeight K b n c e')
    (A A' : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom (splitBC K b n).X.hom]
    (a : A.toGrp ⟶ standardLevi K b n c)
    (r : ParabolicRootPresentation (chamberParabolicHom K b n e) (chamberLeviHom he) a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (a' : A'.toGrp ⟶ standardLevi K b n c)
    (r' : ParabolicRootPresentation (chamberParabolicHom K b n e') (chamberLeviHom he') a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp)
    (u : FinitePlace K) (D : ∀ m : ℕ, GeneralLinearCuspidalData K m)
    (Pi : ∀ k : c.ends, Submodule ℂ (D (c.width k)).space)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ splitBC K b (n - c.last))
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (eT : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (splitBC K b (n - c.last)))).IsMulRightInvariant]
    (Pm : Submodule ℂ (QuotientL2 K (splitBC K b (n - c.last)) T i
      (positiveRationalQuotientHaarMeasure K (splitBC K b (n - c.last)) T i)))
    (rc : ℕ) (Nc : Fin rc → ℕ) (Pc : ∀ j, Submodule ℂ (D (Nc j)).space)
    (s : ∀ (_ : FinitePlace K) (k : c.ends), Fin (c.width k) → ℂˣ)
    (tm : FinitePlace K → Fin (n - c.last) → ℂˣ)
    (ϖ : ∀ v : FinitePlace K, (v.adicCompletion K)ˣ)
    (ψ : ∀ v : FinitePlace K,
      @HarmonicAnalysis.UnitaryAdditiveCharacter (CompletionPadic.padicField v).Carrier _
        (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology)
    (C : ∀ v : FinitePlace K, ArthurNormalization.Conventions.{u,w}
      (CompletionPadic.padicField v) (Correspondence.baseExtension (CompletionPadic.padicField v)))
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length → ClassicalTits.Lattice n)
    (pair : ∀ (v : FinitePlace K) (_ : ComplexCharacterParameter K (chamberParabolic K b n e)),
      Weight n → Pair.{u,w} (CompletionPadic.padicField v)
        (Correspondence.baseExtension (CompletionPadic.padicField v)))
    (cont : ∀ v lam β, (pair v lam β).toFiniteRepresentation.IsContinuous),
    (∀ v, placeOrd v (ϖ v : v.adicCompletion K) = 1) →
    (∀ (v : FinitePlace K) (t : FiniteCompletion K v),
      @HarmonicAnalysis.UnitaryAdditiveCharacter.toAddChar _ _
          (PadicField.canonicalTopologicalData (CompletionPadic.padicField v)).topology (ψ v) t =
        _root_.Langlands.Automorphic.CuspidalWhittaker.localCharacter K v t) →
    (∀ v, Correspondence.IsBaseCharacter (CompletionPadic.padicField v) (ψ v) (C v).ψ) →
    IsGenericGlobalParameter K b (n - c.last) T i hi I eT hc u Pm D rc Nc Pc →
    IsUnramifiedLeviDatum c u D Pi T i hi I eT hc Pm s tm →
    (∀ v, v ≠ u → ∀ lam, ArthurNormalization.BlockPairs (BC.level b c)
      (SplitBC.unramifiedLeviParameter (CompletionPadic.padicField v) b c
        (twistedSatakeParameter b he v (ϖ v) lam (leviSatakeParameter b (s v) (tm v))))
      (pair v lam)) →
    ∃ (f f' : ComplexCharacterParameter K (chamberParabolic K b n e) → ℂ)
      (Df Df' : Set (ComplexCharacterParameter K (chamberParabolic K b n e))),
      IsMeromorphicInCoordinatesOn f Df ∧ IsMeromorphicInCoordinatesOn f' Df' ∧
      ∃ R : ℝ,
        (∀ lam, r.IsRegularParameter hA hT R lam →
          HasProd (fun v : {v : FinitePlace K // v ≠ u} =>
            chamberNormalizingFactor (CompletionPadic.padicField v.1) (C v.1) he' he wt
              (pair v.1 lam) (cont v.1 lam)) (f lam)) ∧
        ∀ lam, r'.IsRegularParameter hA' hT' R
            (weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) →
          HasProd (fun v : {v : FinitePlace K // v ≠ u} =>
            chamberNormalizingFactor (CompletionPadic.padicField v.1) (C v.1) he he' wt
              (pair v.1 lam) (cont v.1 lam)) (f' lam)

end Langlands.Global.ClassicalMatrixModel
