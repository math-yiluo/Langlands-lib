import Langlands.Stabilization.Local.RegularOrbit
import Langlands.Stabilization.Local.CuspidalInsertion
import Langlands.Stabilization.Spectral.Theorem.OrbitalCoefficients
import Langlands.Endoscopy.MW.LeviWeyl

/-! # The geometric comparison at a decomposed test in MW X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.GeometricComparison

open MixedDescent
open Descent Descent.StableCorrespondence Descent.GeometricCoefficients
open Endoscopy.Weighted.OrbitalGerm Endoscopy.MW

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicTwist.Stability
open Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family Langlands.Stabilization.Local.Archimedean WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances AdelicInduction
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}
  {A : Infinity E} {K : AdelicLevels F G}

open Coefficient Spectral.Theorem

/-- A triplet presentation of the endoscopic side of VI.6.11. The ambient
representative is `none` and the proper representatives are indexed by `J`. -/
structure Triplets (V : Finset (FinitePlace F)) where
  W : Type
  [group : Group W]
  [topology : TopologicalSpace W]
  O : Type
  [fo : Finite O]
  I : Type
  Z : Type
  [fz : Fintype Z]
  J : Type
  [fj : Fintype J]
  d : O → TripletBlock F W
  s : Z → LeviSeries F W
  [fixed : ∀ z, Fintype (s z).Fixed]
  p : I → O
  q : (Σ z, (s z).Parameter) → O
  Y : O → Type
  r : ∀ o, {j // q j = o} → Y o
  value : O → ℂ
  w : I → LeviWeylOrbit
  u : StableTerms s
  L : Option J → u.RelevantLevi

attribute [instance] Triplets.group Triplets.topology Triplets.fo Triplets.fz Triplets.fj Triplets.fixed

namespace Triplets
variable (T : Triplets V)

structure DescentData : Prop where
  presents : ∀ o, (T.d o).Presents {i // T.p i = o} (T.r o)
  transport : ∀ z y, Nonempty ((T.s z).Transport y (T.d (T.q ⟨z, y⟩)))
  index : ∀ i, let a := T.d (T.p i)
               (a.E.dual.map a.ι).relIndex (a.T ⊓ a.D.dual) = (T.w i).denominator
  stable : ∀ z y, T.value (T.q ⟨z, y⟩) = ∑ᶠ o, T.u.b z y o
  injective : Function.Injective (fun z : Σ m, (T.L m).J => (T.L z.1).k z.2)
  other : ∀ z, (∀ m j, (T.L m).k j ≠ z) → T.u.VanishingData ↥(places V) z
  compare : ∀ m, (T.L m).Comparison
  full : (T.L none).orbit.H = ⊤

def endoscopic : ℂ := ∑ᶠ i, (mwCoefficient (T.d (T.p i)).A : ℂ) *
  (T.w i).total (fun _ => T.value (T.p i))

/-- Use the transferred class distributions as the coefficients `a` of VI.6.11
and identify its linear form with evaluation in the indicated coordinates. -/
def Reads (m : Option T.J) (C : GeometricCoefficients.System.{0} F (places V)) (i : C.I)
    (b : Dist (C.input i).ordinary →ₗ[ℂ] ℂ) : Prop :=
  ∃ (e : (C.input i).Class ≃ (T.L m).C) (h : Dist (C.input i).ordinary ≃ₗ[ℂ] (T.L m).A),
    (∀ O, h (C.AE i O) = (T.L m).a (e O)) ∧ ∀ z, (T.L m).I (h z) = b z

end Triplets

/-- Representatives for rational conjugacy, coefficient systems at the fixed
ambient test, and the selected Levi with its specified embedding and origin. -/
structure Expansion (R : ProperLeviMap D E) (K : AdelicLevels F G) (V : Finset (FinitePlace F)) where
  T : Triplets V
  B : GeometricSide.{0} D K V
  φ : D.Test
  L : T.J → LeviSpace D.theta.asIso
  proper : ∀ j, SubgroupFunctor.range (L j).m ≠ ⊤
  exhaustive : ∀ l : LeviSpace D.theta.asIso, SubgroupFunctor.range l.m ≠ ⊤ →
    ∃ j g, l.Transports (L j) g
  distinct : ∀ j k g, (L j).Transports (L k) g → j = k
  weyl : ∀ j, let w := (T.L (some j)).orbit
              (↥w.N ⧸ w.H.subgroupOf w.N) ≃ ↥((L j).weyl (L j))
  X : T.J → RegularOrbit.Levi V
  identify : ∀ j, (X j).B.G ≅ (L j).M
  equivariant : ∀ j, (X j).B.X.twist.hom ≫ (identify j).hom =
    (identify j).hom ≫ (L j).origin.actM.hom
  j₀ : T.J
  selected : M ≅ (L j₀).M
  same : HEq (identify j₀) selected
  inclusion : selected.hom ≫ (L j₀).m = R.levi ≫ R.incl
  origin : (L j₀).origin.z = R.z

namespace Expansion
variable (P : Expansion R K V)

abbrev main := P.X P.j₀

def scalar : ℂ := -(Nat.card ↥((P.L P.j₀).weyl (P.L P.j₀)) : ℂ)⁻¹

def ambient (O : P.B.Class) : ℂ := (P.B.C.input P.B.j).invariant O (P.B.tests P.φ)

def ordinary : ℂ := (P.T.L none).orbit.total (fun _ => ∑ᶠ O, P.ambient O) +
  ∑ j, (P.X j).total (P.T.L (some j)).orbit (P.X j).ordinary

/-- Local test representatives including the unit outside the chosen places.
The maps at infinity give the function coordinates on the test spaces. -/
def Represents (S : Family R V) (A : Infinity E) (f : S.Test) (g : A.Test)
    (value : ∀ v, (A.B v).C.Test →ₗ[ℂ] (PlaceGroupPoints F G (.inl v) → ℂ)) : Prop :=
  (∀ v, Function.Injective (value v)) ∧
  ∃ h : ∀ u : Place F, PlaceGroupPoints F G u → ℂ, Decomposed K V h P.φ ∧
    (∀ i : ↥V, ∃ a : HarmonicAnalysis.SchwartzBruhat (rationalPoints (S.A i).ambient.X.G),
      (S.A i).ambient.X.tests.classOf a = (f i).val ∧ ∀ x, a x =
        h (.inr i.val) (AdelicGroupPoints.atPlace F G (.inr i.val) ((S.A i).ambient.single x))) ∧
    ∀ v, ∃ a, (A.B v).C.classOf a = g v ∧ value v a = h (.inl v)

structure Conditions (S : Family R V) (A : Infinity E) (ev : A.Forms)
    (f : S.Test) (g : A.Test) (t : P.main.B.ordinary.Q) (U : CuspidalInsertion.Side S A) : Prop where
  data : P.T.DescentData
  top : P.T.Reads none P.B.C P.B.j (Module.Dual.eval ℂ _ (P.B.tests P.φ))
  lower : ∀ j, P.T.Reads (some j) (P.X j).C (P.X j).i (P.X j).IE
  test : ∃ value, P.Represents S A f g value
  applicable : Applicable S f
  exceptional : ∀ O ∈ P.B.exceptional, ∀ k, P.B.value O k P.φ = 0
  proper : ∀ j, (P.X j).Proper
  removed : ∀ j, j ≠ P.j₀ → (P.X j).Removed S f
  selected : P.main.Selected S A ev f g t
  cusp : ∃ i k, i ≠ k ∧ CuspidalInsertion.At S f i ∧ CuspidalInsertion.At S f k ∧ U.Splits i k

end Expansion

structure Inputs : Prop where
  descent : GeometricRearrangementStatement.{0,0,0,0,0,0,0}
  orbital : OrbitalCoefficientsStatement.{0,0}
  regular : RegularOrbit.Statement
  localResults : RegularOrbit.Inputs
  cusp : CuspidalInsertion.Statement

/-- The comparison with a regular support place and two cuspidality places
among the finite places. The scalar uses the rational Weyl set of the Levi. -/
def Statement : Prop :=
  Inputs → ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {K : AdelicLevels F G} {V : Finset (FinitePlace F)}
    (S : Family R V) (A : Infinity E), FiniteDescent.Realized S → A.Links →
    (∃! ev, A.Evaluates ev) ∧ ∀ ev, A.Evaluates ev → ∀ (f : S.Test) (g : A.Test)
      (P : Expansion R K V) (t : P.main.B.ordinary.Q) (U : CuspidalInsertion.Side S A),
      P.Conditions S A ev f g t U → Finite P.T.I ∧ Function.HasFiniteSupport P.ambient ∧
      (∀ j, Function.HasFiniteSupport (P.X j).ordinary ∧ Function.HasFiniteSupport (P.X j).endoscopic) ∧
      Function.HasFiniteSupport (P.main.unweighted t) ∧ P.scalar ≠ 0 ∧
      P.ordinary - P.T.endoscopic = P.scalar * U.geometric P.main.B t (A.h (S := S) f g)

#check Expansion.Conditions
#check Statement

end Langlands.Stabilization.Local.GeometricComparison
