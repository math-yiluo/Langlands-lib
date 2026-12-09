import Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityAssemblyStatement
import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement
import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms

noncomputable section

universe uV uW

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.FiniteUnitary (IsSplitPlace IsDivisionAbove IsQuasiSplitAt)
open Langlands.Automorphic Langlands.Unramified
open Langlands.GaloisRepresentation (Objects)

section Datum

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

/-- **The Galois representation of a cohomological automorphic transfer** (Clozel 1991,
the proof of Théorème 5.3 and §5.3, printed pp. 141–144, with Kottwitz 1992, Theorem 1
and §6). Let `D` be a division algebra and suppose `3 ≤ n` or the totally real field has
a real place other than the distinguished one (`n = r + 1`). Let `c` be a cuspidal class of
`GL_n` over `F`,
and let `π_f`, `ρ` over a number field `K` with `j : K → ℂ` and the small level `U` be an
output of Clozel's transfer for `c` (`IsClozelSimilitudeTransfer`) such that `π_f` has a
nonzero vector fixed by `K_U` and is a cohomological automorphic finite part in the middle
degree `r` with coefficients `ρ` through `j`
(`CentralSimpleUnitaryData.IsCohomologicalAutomorphicFinitePart`). Then for every prime `ℓ`
and every isomorphism `ιℓ : ℂ ≅ ℚ̄_ℓ` there are `a ≥ 1` and a continuous representation `R`
of `Gal(F̄/F)` over `ℚ̄_ℓ` of dimension `a n` associated with `c` in Clozel's arithmetic
normalization with multiplicity `a` (`IsClozelAssociatedAt`). -/
def HarrisCohomologicalTransferGaloisStatement : Prop :=
  ∀ [CompactSpace (AdeleQuotient F)],
  D.IsDivision →
  (3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) →
  ∀ (c : CuspidalOperatorRealization.IsoClass F r)
    {K : Type} [Field K] [NumberField K] (j : K →+* ℂ)
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
    (U : SmallCMLevel D),
    IsClozelSimilitudeTransfer D C c j πf ρ U →
    (∃ v : V, v ≠ 0 ∧ ∀ g ∈ (inverseOpposite U.obj).subgroup, πf g v = v) →
    D.IsCohomologicalAutomorphicFinitePart C j πf ρ r →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ιℓ : ℂ ≃+* PadicAlgCl ℓ),
      ∃ (a : ℕ) (R : Objects.{0, 0, uV} F (PadicAlgCl ℓ)),
        0 < a ∧ R.val.rank = a * (r + 1) ∧
          CuspidalOperatorRealization.IsoClass.IsClozelAssociatedAt.{0, 0, uV, 0}
            c ιℓ.toRingHom R a

/-- **Clozel's transfer as a cohomological automorphic finite part** (Clozel 1991, (5.18)
on printed p. 139 and the CM case on p. 143, with Kottwitz 1992, printed p. 655). Under the
hypotheses of `ClozelSimilitudeTransferStatement`, the transfer can be chosen so that its
finite part `π_f` has a nonzero vector fixed by the level of `U` and is a cohomological
automorphic finite part in the middle degree `r` with coefficients `ρ` through `j`. It is
`ClozelMiddleDegreeOccurrenceStatement` with the occurrence read on the automorphic side. -/
def ClozelAutomorphicOccurrenceStatement : Prop :=
  ∀ [CompactSpace (AdeleQuotient F)],
  D.IsDivision →
  (3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) →
  ∀ v₀ : Langlands.Global.FinitePlace E, IsSplitPlace E F v₀ →
    IsDivisionAbove (K := F) (A := A) v₀ →
    (∀ v : Langlands.Global.FinitePlace E, v ≠ v₀ →
      IsQuasiSplitAt D.toSecondKindInvolution (r + 1) v) →
  ∀ (c : CuspidalOperatorRealization.IsoClass F r) (w : Langlands.Global.FinitePlace F),
    w.asIdeal.LiesOver v₀.asIdeal →
    c.HasRegularHighestWeight → c.IsConjugateSelfDual →
    CuspidalOperatorRealization.IsoClass.HasSupercuspidalComponent.{0, 0} c w →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ)
      (V : Type) (_ : AddCommGroup V) (_ : Module K V)
      (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
      (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : Module.Finite K W)
      (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
      (U : SmallCMLevel D),
      IsClozelSimilitudeTransfer D C c j πf ρ U ∧
        (∃ v : V, v ≠ 0 ∧ ∀ g ∈ (inverseOpposite U.obj).subgroup, πf g v = v) ∧
        D.IsCohomologicalAutomorphicFinitePart C j πf ρ r

end Datum

/-- **The automorphic occurrence on every datum.** For every Kottwitz datum in universe `0`
of rank `n = r + 1` with `A` finite over `ℚ`, `ClozelAutomorphicOccurrenceStatement`. -/
def ClozelAutomorphicOccurrenceEveryDatumStatement : Prop :=
  ∀ {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
    {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [IsQuadraticExtension ℚ L] [Algebra L F]
    {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
      (harrisCMSection E (algebraMap L F) τ₀))
    [Module.Finite ℚ A],
    ClozelAutomorphicOccurrenceStatement D C

/-- **The Galois representation of a cohomological automorphic transfer on every datum.**
For every Kottwitz datum in universe `0` of rank `n = r + 1` with `A` finite over `ℚ`,
`HarrisCohomologicalTransferGaloisStatement`, with the Galois representations in universe
`uV`. -/
def HarrisCohomologicalTransferGaloisEveryDatumStatement : Prop :=
  ∀ {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
    {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [IsQuadraticExtension ℚ L] [Algebra L F]
    {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
      (harrisCMSection E (algebraMap L F) τ₀))
    [Module.Finite ℚ A],
    HarrisCohomologicalTransferGaloisStatement.{uV} D C

/-- **Assembly of the geometric endpoint from the automorphic occurrence** (Clozel 1991,
the proof of Théorème 5.3 and §5.3, printed pp. 141–144, with Harris 1997, §§1–2).
The one-place division datum, Clozel's transfer as a cohomological automorphic finite part
on every datum and the Galois representation of such a transfer on every datum imply the
geometric endpoint `HarrisEvenGeometricMultiplicityStatement` for CM fields in universe `0`. -/
def HarrisEvenGeometricMultiplicityPurityAssemblyStatement : Prop :=
  Langlands.Shimura.FiniteUnitary.HarrisEvenOnePlaceDatumStatement →
  ClozelAutomorphicOccurrenceEveryDatumStatement →
  HarrisCohomologicalTransferGaloisEveryDatumStatement.{uV} →
  HarrisEvenGeometricMultiplicityUniverseZeroStatement.{uV, uW}

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
