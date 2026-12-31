import Langlands.Stabilization.Descent.ExceptionalParametersProof
import Langlands.Stabilization.Descent.ParameterLocalizationProof
import Langlands.Stabilization.Descent.TripletDescentProof
import Langlands.Stabilization.Spectral.Theorem.ClosingProof
import Langlands.Stabilization.Global.HeckeSpectralLabels

/-! # Geometric coefficient recovery for the twisted Hecke comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.AdelicTwist.Stability
open Langlands.Stabilization.Spectral.Theorem Langlands.Stabilization.Descent

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r u v w q t z

variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    (W : Formula.{v,w,v,w,0,q} B d) (family : Set (Situation.{v,w,v,w,0,q} F))

/-- The distinguished member has the same model, spectrum, family, and
geometric systems as the formula used for the Hecke comparison. -/
def mwSituation : Situation.{v,w,v,w,0,q} F where
  G := X.G
  D := T
  K := K
  ram := ram
  I := I
  S := S
  N := N
  P := U.model
  d := d
  E := B
  geometry := W.geometry

/-- The geometric and spectral input at each member may use the two
identities at strictly smaller dimensions. Keep the particular formula
`W` fixed for the distinguished member. -/
structure MWInduction : Prop where
  auxiliary : ∀ C ∈ family,
    (∀ R ∈ insert (mwSituation U W) family, R.D.dim < C.D.dim → R.GlobalIdentities) →
      Situation.Inputs.{v,w,v,w,0,q,t,z} C
  main : (∀ R ∈ family, R.D.dim < T.dim → R.GlobalIdentities) →
    W.Induction ∧ Formula.Separation.{v,w,v,w,0,q,t,z} W N ∧
      ∀ V hr, (W.geometry V hr).Independent

/-- Close the geometric identity at each occurrence, and then the parameter
identity under the localization and nonexceptional hypotheses of VII.3.6. -/
def MWRecovery : Prop :=
  (∀ C ∈ insert (mwSituation U W) family, C.GlobalIdentities) ∧
  ∀ (V : Finset (FinitePlace F)) (R : GeometricCoefficients.System.{q} F (places V)),
    Situation.Covers (insert (mwSituation U W) family) V R →
    R.VI54Statement ∧ ∀ L : R.Parameters, L.ExceptionalVI54Statement ∧
      ((∀ i, (L.data i).CentreCompatibility) →
       (∀ i, (L.data i).RationalLocalization) → L.EndoscopicLocalization →
       (∀ i x, x ∉ (L.data i).exceptional → L.AE i x = (L.data i).invariant x) →
       L.VII110iStatement)

variable {U W family}

/-- At each level the pair identity and the residual orbital coefficients
are obtained on the original data. Class distributions agree everywhere. -/
theorem MWRecovery.atLevel (h : MWRecovery U W family) (V) (hr : ram ⊆ V) :
    HeckeRegroup.AtPairs B d V ∧
      (∀ O ∈ (W.geometry V hr).exceptional,
        (W.geometry V hr).rows.a O = (W.geometry V hr).rows.b O) ∧
      ∀ O, (W.geometry V hr).C.AE (W.geometry V hr).j O =
        ((W.geometry V hr).C.input (W.geometry V hr).j).invariant O := by
  have hC := h.1 (mwSituation U W) (Set.mem_insert _ _)
  exact ⟨hC.2.1 V hr, hC.2.2.2 V hr⟩

namespace MWInduction

/-- Specialization when the lower comparisons have already been made. -/
theorem single (U : P.ComparisonData N d) (hi : W.Induction)
    (hs : Formula.Separation.{v,w,v,w,0,q,t,z} W N)
    (hind : ∀ V hr, (W.geometry V hr).Independent) :
    MWInduction.{r,u,v,w,q,t,z} U W ∅ :=
  ⟨fun _ hempty => False.elim hempty, fun _ => ⟨hi, hs, hind⟩⟩

/-- Simultaneous induction with the distinguished comparison inserted. -/
theorem recover (h : MWInduction.{r,u,v,w,q,t,z} U W family) : MWRecovery U W family := by
  have step : ∀ C ∈ insert (mwSituation U W) family,
      (∀ R ∈ insert (mwSituation U W) family, R.D.dim < C.D.dim → R.GlobalIdentities) →
        Situation.Inputs.{v,w,v,w,0,q,t,z} C := by
    intro C hc ih
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · obtain ⟨hi, hs, hind⟩ := h.main fun R hr => ih R (Set.mem_insert_of_mem _ hr)
      exact ⟨U.realizes, U.endoscopy, P.full, hind, W, rfl, hi, hs⟩
    · exact h.auxiliary C hc ih
  obtain ⟨hall, hcov⟩ := (closing.{v,w,v,w,0,q,t,z} tripletDescent).2 _ step
  refine ⟨hall, ?_⟩
  intro V R cover
  obtain ⟨hvi, hexc⟩ := hcov V R cover
  refine ⟨hvi, fun L => ⟨hexc L, ?_⟩⟩
  intro hc hr he hoff
  obtain ⟨ha, hb, _⟩ := GeometricCoefficients.System.Parameters.parameterLocalization
    F (places V) R L hr he
  exact ((GeometricCoefficients.System.Parameters.exceptionalParameters
    F (places V) R L hc ha hb).2 hoff).2 (hexc L)

/-- Retain the induction and separation on the original expansion for
further comparisons at the same labels. -/
theorem comparison (h : MWInduction.{r,u,v,w,q,t,z} U W family) :
    MWRecovery U W family ∧ U.Conclusion ∧ W.Induction ∧
      Formula.Separation.{v,w,v,w,0,q,t,z} W N ∧
      ∀ V hr g hg, (W.expansion V hr g hg).difference = 0 ∧
        (W.geometry V hr).difference g = 0 := by
  have H := h.recover
  have hC := H.1 (mwSituation U W) (Set.mem_insert _ _)
  obtain ⟨hi, hs, _⟩ := h.main fun R hr _ => H.1 R (Set.mem_insert_of_mem _ hr)
  refine ⟨H, U.of_pairs heckeRealization HeckeSpectralLabels.laws hC.2.1, hi, hs, ?_⟩
  intro V hr g hg
  have hz : (W.geometry V hr).difference g = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro O
    unfold GeometricSide.term
    rw [(H.atLevel V hr).2.2 O, sub_self]
  exact ⟨(W.regroup V hr g hg).trans hz, hz⟩

end MWInduction
end Langlands.Endoscopy.GlobalPacket.Exhaustion
