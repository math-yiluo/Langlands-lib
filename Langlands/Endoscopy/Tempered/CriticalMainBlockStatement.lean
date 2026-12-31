import Langlands.Endoscopy.Tempered.CriticalMWStatement
import Langlands.Stabilization.Global.HeckeLocalCharacter
import Langlands.Stabilization.Global.HeckeSpectralImage

/-! # Single-block vectors and the discrete term of a critical comparison -/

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

namespace Langlands.Endoscopy.Tempered
open Generic Langlands.Stabilization.Global HeckeSpectrum

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n α β

/-- Data on one vector of each irreducible in the normalized action.
The outside level may depend on the representation. -/
def BlockVectors
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {C : CuspidalData.{B}} {N : ℕ} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {κ : Type β} (H : HeckeLevi X A κ) (Φ : HeckeParameter X K C N) : Prop :=
  ∀ W, IsIrreducibleSubrepresentation H.B.action W →
    ∃ (b : GlobalGL.Block C.Class) (S : Finset (FinitePlace F)) (y : Lp ℂ 2 (canonicalMeasure F X.G)),
      b.degree = N ∧ y ∈ W ∧ y ≠ 0 ∧ (∀ k ∈ outside (G := X.G) X.U.K S, H.B.action k y = y) ∧
      ∀ᶠ p in cofinite, ∀ hp : p ∉ X.U.bad, ∃ z : FrobeniusClass (X.U.L p).toMatrixLGroup,
        (∀ g s, IsDoubleCosetTransversal (X.U.K p).toSubgroup g s →
          (∑ k ∈ s.image (ofPlace F X.G (.inr p)), H.B.action k y) = X.U.eval p z g • y) ∧
        ∀ w : FinitePlacesAbove K p, b.label ∈ Φ.unramified w.val b.m ∧
          ∀ x : FrobeniusLift (X.U.L p).toMatrixLGroup, Quotient.mk _ x = z →
            let j := Φ.std.index p hp w
            Matrix.charpoly ((x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j) =
              Φ.blockPolynomial w.val b

/-- Use the same single-block input for every display of the twisted trace
formula. The assembled critical parameter receives no main term. -/
def CriticalMainBlockStatement : Prop :=
  ∀ {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    {X : HeckeStage E.setting.K} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (Φ : HeckeParameter X E.setting.E E.setting.C E.setting.N)
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type β} (H : HeckeLevi X A κ),
    BlockVectors H Φ → Φ.Rigid →
    let φ := E.linear assembled deg
    ∀ V (J : HeckeJoint X V), H.DiscreteBlocks Φ J ∧
      (∀ a : J.pairs, classOf (J.family a) = Φ.c φ →
        (J.label a).parts X.U.K V H.B.action H.B.norm_action = ∅) ∧
      ∀ (t : ℝ) (f : X.Level V), (∑' a : J.fibre (id ∘ classOf) t (Φ.c φ), H.main J f a.val) = 0

end Langlands.Endoscopy.Tempered
