import Langlands.Stabilization.Local.GeometricComparison
import Langlands.Stabilization.Local.SpectralInsertion
import Langlands.Stabilization.Local.InsertionScalar
import Langlands.Stabilization.Local.PeakComparison

/-! # Integrated comparison with the inserted Levi spectrum in MW X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical TensorProduct
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Spectral
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Local.TraceInsertion

open MixedDescent Weighted FiniteEpsilon LeviPeak Descent
open Endoscopy.SimultaneousTransfer AdelicTwist.Stability
open scoped Endoscopy.SimultaneousTransfer.PointInstances AdelicInduction
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M} {R : ProperLeviMap D E}
  {K : AdelicLevels F G} {ram V : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {B : AdelicEndoscopicFamily.{v,w,v',w',u} S}
  {P : AdelicDiscreteModel D} {L : AdelicDiscreteModel E}

/-- A joint presentation of the mixed tensor and the function before height cutoff.
Use local almost compact representatives and units away from the level. -/
def Represents (C : Family R V) (A : Infinity E) (f : C.Test) (g : A.Test)
    (J : AdelicLevels F M) (h : Cut L) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ) (b : Fin n → ∀ i, (twistedHeight (C.A i).levi.X.α).ac)
    (c : Fin n → ∀ v, (A.X v).ac) (q : Fin n → ∀ u, PlaceGroupPoints F M u → ℂ),
    (∀ j i x, (b j i).val x = q j (.inr i.val)
      (AdelicGroupPoints.atPlace F M (.inr i.val) ((C.A i).levi.single x))) ∧
    (∀ j v x, (c j v).val x = q j (.inl v) (A.iso v x)) ∧
    A.h (S := C) f g = ∑ j, a j •
      (PiTensorProduct.tprod ℂ (fun i => (sourceChart (C.A i).levi.X).almost.classOf (b j i)) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ (fun v => (A.X v).project (c j v))) ∧
    ∀ x, h.h x = if ∀ p ∉ V, AdelicGroupPoints.atPlace F M (.inr p) x ∈ J.L p then
      ∑ j, a j * ∏ u ∈ places V, q j u (AdelicGroupPoints.atPlace F M u x) else 0

/-- The two spectral expansions on the ambient group are taken at the
modulations of one geometric test. Each datum has a separate stable identity. -/
structure Ambient (Q : GeometricComparison.Expansion R K V) (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (P : AdelicDiscreteModel D) (d : I → ℂ) (b : P.A → D.Test)
    (Z : ∀ p, B.TraceExpansion false (S.trace d) V (b p)) where
  test : Q.φ = b 0
  twists : Twists P b
  datum : Q.T.I → ↥(B.E V)
  weight : ∀ i, (Coefficient.mwCoefficient (Q.T.d (Q.T.p i)).A : ℂ) = B.weight (datum i).val
  ordinary : Q.ordinary = ∫ p, (Z p).invariant (b p)
  integrable : ∀ j, Integrable (fun p => (Z p).stable j ((Z p).g j))
  stable : ∀ j, (∑ᶠ i, if datum i = j then (Q.T.w i).total (fun _ => Q.T.value (Q.T.p i)) else 0) =
    ∫ p, (Z p).stable j ((Z p).g j)

/-- Geometric coordinates and a proper spectral expansion on the selected
Levi. The parameter of the latter is the external central frequency. -/
structure Presentation (R : ProperLeviMap D E) (K : AdelicLevels F G) (J : AdelicLevels F M)
    (V : Finset (FinitePlace F)) (h : Cut L) where
  Q : GeometricComparison.Expansion R K V
  C : Family R V
  A : Infinity E
  ev : A.Forms
  fin : FiniteDescent.Realized C
  links : A.Links
  evaluates : A.Evaluates ev
  f : C.Test
  g : A.Test
  t : Q.main.B.ordinary.Q
  U : CuspidalInsertion.Side C A
  geometric : Q.Conditions C A ev f g t U
  represents : Represents C A f g J h
  W : Type
  [group : Group W]
  [topology : TopologicalSpace W]
  index : Type u
  z : index → ℂ
  T : L.A → ProperExpansion.{v,w,v',w',u} E V W false z
  split : ∃ i k, i ≠ k ∧ CuspidalInsertion.At C f i ∧ CuspidalInsertion.At C f k ∧
    ∀ᵐ p, SpectralInsertion.Splits C A f g i k (T p)
  integrable : ∀ j : Labels E J V, Integrable (L.value J V j.1 j.2 (h.test 0))
  trace : Summable (fun j : Labels E J V => height h j 0) →
    U.geometric Q.main.B t (A.h (S := C) f g) =
      (∑' j : Labels E J V, ∫ p, L.value J V j.1 j.2 (h.test 0) p) + ∫ p, (T p).invariant

attribute [instance] Presentation.group Presentation.topology

/-- Full comparison at one translated test, before cancelling the ambient proper terms. -/
def Statement : Prop :=
  GeometricComparison.Statement → GeometricComparison.Inputs → InsertionScalar.Statement →
  SpectralInsertion.Statement.{v,w,v',w',u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} {R : ProperLeviMap D E}
    {K : AdelicLevels F G} {ram V : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (P : AdelicDiscreteModel D) (d : I → ℂ) {L : AdelicDiscreteModel E}
    {J : AdelicLevels F M} {h : Cut L} (b : P.A → D.Test)
    (Z : ∀ p, B.TraceExpansion false (S.trace d) V (b p)) (Y : Presentation.{v,w,v',w',u} R K J V h),
    Nonempty (Ambient Y.Q B P d b Z) →
    InsertionScalar.scalar R ≠ 0 ∧ Y.Q.scalar = InsertionScalar.scalar R ∧
    (∀ᵐ p, (Y.T p).invariant = 0) ∧
    (∀ p j, (B.source j.val).tests.IsMatch V (b p) ((Z p).g j)) ∧
    let δ := fun p => CentralComparison.difference B d (b p) (Z p).g (Z p).proper
    Summable (fun j : Labels E J V => height h j 0) → Integrable δ →
      Integrable (fun p => (Z p).invariant (b p)) ∧
      (∫ p, δ p) = InsertionScalar.scalar R * ∑' j : Labels E J V, height h j 0

#check Ambient
#check Presentation
#check Statement

end Langlands.Stabilization.Local.TraceInsertion
