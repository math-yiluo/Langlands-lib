import Langlands.Stabilization.Local.CuspidalInsertion
import Langlands.Stabilization.Local.FiniteIsolation
import Langlands.Stabilization.Local.EpsilonBound
import Langlands.Stabilization.Spectral.AdelicProperComparison

/-! # Cuspidal factors and the proper spectral terms in MW X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.SpectralInsertion

open MeasureTheory Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Spectral BaseChange HarmonicAnalysis

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicTwist.Stability MixedDescent Descent WeightedCharacters
attribute [local instance] SphericalModel.affine SphericalModel.finiteType
open Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family
open scoped Endoscopy.SimultaneousTransfer.PointInstances AdelicInduction
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

universe v w v' w' u

variable {A : Infinity E}

/-- Proper compact rows descend in the original group. At the bottom,
Fourier synthesis of an induced functional gives the epsilon row. -/
def DescentAt (B : CuspidalInsertion.Factors S A) (i : ↥V) : Prop :=
  (∀ l, l ≠ ⊤ → ∃ (N : SourceSpace (FiniteCompletion F i.val))
    (L : SourceLevi (S.A i).ambient.X N) (d : Module.Dual ℂ N.tests.Q),
    (¬ ∃ g, ∀ m, (rationalTwist (S.A i).ambient.X.α).conj g ((S.A i).L.L.chart.j m) ∈
      Set.range L.L.chart.j) ∧
    ∀ x, B.fin i l (S.compact i x) = d (L.constant S.laws x.val)) ∧
  ∃ T ∈ EpsilonBound.induced (S.A i).levi.X S.laws, ∃ p, ∀ x,
    B.fin i ⊥ (Twisted.epsilon (S.C i) (S.B i) x) =
      Schwartz.classSpectralFunction (sourceChart (S.A i).levi.X) T
        (Twisted.epsilon (S.C i) (S.B i) x) p

/-- Unweighted product of the ordinary rows. -/
def Product (B : CuspidalInsertion.Factors S A) (b : CuspidalInsertion.Form S A) : Prop :=
  ∀ x y, b (PiTensorProduct.tprod ℂ x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ y) =
    ∏ v, B.rows x y v ⊥

/-- Allow pointwise limits of finite linear combinations of split forms,
including unweighted products on induced representations. -/
def rows (S : Family R V) (A : Infinity E) (i k : ↥V) : Set (S.Target ⊗[ℂ] A.Target → ℂ) :=
  closure ((fun b : CuspidalInsertion.Form S A => ⇑b) ''
    (Submodule.span ℂ {b | ∃ B : CuspidalInsertion.Factors S A,
      (B.Splits b ∨ Product B b) ∧ DescentAt B i ∧ DescentAt B k} :
      Set (CuspidalInsertion.Form S A)))

variable {W : Type} [Group W] [TopologicalSpace W] {J : Type u} {a : J → ℂ}

/-- The local values of X.4.9 at the mixed tensor, in terms of split
functionals on the full tensor space. -/
def Splits (S : Family R V) (A : Infinity E) (f : S.Test) (g : A.Test) (i k : ↥V)
    (T : ProperExpansion.{v,w,v',w',u} E V W false a) : Prop :=
  ∀ m l, let C := (T.C m).invariant l
         ∀ b, (T.P m).projected l b ≠ 0 → ∀ y, ∀ᵐ p ∂C.measures y,
           ∃ H ∈ rows S A i k, C.localValue b y p = H (A.h (S := S) f g)

/-- In the full spectral expansion on the selected Levi the proper part
vanishes already at each label. -/
def Statement : Prop :=
  SinglePlace.Statement → ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {W : Type} [Group W] [TopologicalSpace W]
    {J : Type u} {a : J → ℂ} (S : Family R V) (A : Infinity E) (f : S.Test) (g : A.Test)
    (i k : ↥V), i ≠ k → CuspidalInsertion.At S f i → CuspidalInsertion.At S f k →
    (∀ H ∈ rows S A i k, H (A.h (S := S) f g) = 0) ∧
    ∀ T : ProperExpansion.{v,w,v',w',u} E V W false a, Splits S A f g i k T →
      (∀ m l b, (T.P m).projected l b ≠ 0 → ((T.C m).invariant l).value b = 0) ∧
      (∀ m l, (T.C m).ordinary l = 0) ∧ (∀ m, Summable (T.C m).ordinary) ∧ T.invariant = 0

#check Splits
#check Statement

end Langlands.Stabilization.Local.SpectralInsertion
