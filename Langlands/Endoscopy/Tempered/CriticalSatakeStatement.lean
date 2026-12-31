import Langlands.Endoscopy.Tempered.CriticalMainBlockStatement
import Langlands.Endoscopy.Tempered.CriticalStringStatement

/-! # Local Satake inputs for a single block on the main group -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.AdelicFunctoriality Langlands.GroupScheme Langlands.Analysis
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Unramified Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum

universe B α β

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear K (Fin n))
  inferInstance

/-- Characteristic polynomial of the spectrum in the chosen normalization. -/
def satakeProduct (a : ℂˣ) (t : Multiset ℂˣ) : Polynomial ℂ :=
  (t.map fun u => Polynomial.X - Polynomial.C ((a : ℂ) * (u : ℂ))).prod

/-- Comparison of the normalized main action with canonical linear constituents.
Only the standard spherical scalars enter on the canonical side. -/
def StandardCharts
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {r : ℕ} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {κ : Type β} (H : HeckeLevi X A κ) (std : StandardCoordinates X K (r + 1))
    (τ : FinitePlace K → ℂˣ) : Prop :=
  let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
  let hG := isConnectedReductive_generalLinear K (Fin (r + 1))
  ∀ W, IsIrreducibleSubrepresentation H.B.action W →
    ∃ (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure K G)))
      (V : Finset (FinitePlace F)) (y : Lp ℂ 2 (canonicalMeasure F X.G)),
      IsIrreducibleSubrepresentation (canonicalL2RightAction K G centralSplitTorusCharacter hG) P ∧
      y ∈ W ∧ y ≠ 0 ∧ (∀ k ∈ outside (G := X.G) X.U.K V, H.B.action k y = y) ∧
      ∀ᶠ p in cofinite, ∀ (hp : p ∉ X.U.bad) (t : FinitePlacesAbove K p → Eigenvalues (r + 1)),
        (∀ w : FinitePlacesAbove K p,
          ∃ χ : SphericalHeckeAlgebra (CompletionPadic.padicField w.val) r →ₐ[ℂ] ℂ,
            HasSphericalHeckeCharacterOn (canonicalL2LocalAction K r w.val) P χ ∧
            ∀ i : Fin (r + 2), χ (standardHeckeElement (CompletionPadic.padicField w.val) r i) =
              standardHeckeScalar (CompletionPadic.padicField w.val) (t w) i) →
        ∃ z : FrobeniusClass (X.U.L p).toMatrixLGroup,
          (∀ g s, IsDoubleCosetTransversal (X.U.K p).toSubgroup g s →
            (∑ k ∈ s.image (ofPlace F X.G (.inr p)), H.B.action k y) = X.U.eval p z g • y) ∧
          ∀ (w : FinitePlacesAbove K p) (x : FrobeniusLift (X.U.L p).toMatrixLGroup),
            Quotient.mk _ x = z →
            let j := std.index p hp w
            Matrix.charpoly ((x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j) =
              satakeProduct (τ w.val) (t w)

/-- Only single cuspidal presentations in ranks dividing the total degree
need a label, with a matching Frobenius polynomial off a finite set. -/
def CuspidalPolynomials
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {C : CuspidalData.{B}} {N : ℕ} {X : HeckeStage F}
    (Φ : HeckeParameter X K C N) (τ : FinitePlace K → ℂˣ) : Prop :=
  ∀ (d : ℕ), d + 1 ∣ N → ∀ (S : CuspidalOperatorRealization K d)
    (Q : CuspidalSpectralPresentation.{0,0} S), CuspidalPairPoles.IsTrivialOnSplitCentre S →
    ∃ l : C.Class d.succPNat, ∀ᶠ w in cofinite, ∀ hw : w ∉ Q.exceptional,
      l ∈ Φ.unramified w d.succPNat ∧
      Matrix.charpoly (lWeil (Φ.finite w d.succPNat l).val frobenius).val =
        satakeProduct (τ w) (Q.spectralSystem.eigenvalues w hw)

/-- Assemble the local charts and cuspidal label comparisons into one
block per irreducible of the normalized main action. -/
def CriticalSatakeStatement : Prop :=
  GeneralLinearCuspidalDatumGramClassStatement →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {C : CuspidalData.{B}} {r : ℕ} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {κ : Type β} {H : HeckeLevi X A κ} {Φ : HeckeParameter X K C (r + 1)}
    {τ : FinitePlace K → ℂˣ},
    StandardCharts H Φ.std τ → CuspidalPolynomials Φ τ → BlockVectors H Φ

end Langlands.Endoscopy.Tempered
