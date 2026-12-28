import Langlands.Endoscopy.CoTempered.FlagRectangle
import Langlands.Endoscopy.CoTempered.ReorderFactors
import Langlands.Endoscopy.CoTempered.IntegralValue
import Langlands.Representation.Aubert.General.DynamicInductionFiniteLength
import Langlands.Representation.Aubert.General.RationalStandardFiniteLength
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTwist

/-! # Matching the reordering factors by a common Levi calculation -/

noncomputable section
open Filter _root_.Topology
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed Aubert.General
universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K}

namespace Series.WeylChange
variable (D : A.WeylChange B)
local notation "P" => A.D.toLevi
local notation "Q" => D.w.pullback

/-- A line in the unramified parameter space and a pair of same-Levi
products before normalization. -/
structure Comparison (D : A.WeylChange B) (m : Parameters b k) where
  line : ℂ → Parameters b k
  tends : Tendsto line (𝓝 0) (𝓝 m)
  S : Set (LeviParabolic A.D.M)
  source : A.D.toLevi ∈ S
  target : D.w.pullback ∈ S
  J : ∀ z, SameLeviFamily A.D.M (A.mixedRep (line z))
  factor : ℂ → LeviParabolic A.D.M → LeviParabolic A.D.M → ℂ
  product : SameLeviFamily.PlancherelOn S (fun z => A.mixedRep (line z)) J factor
  regular : Dense {z | factor z A.D.toLevi D.w.pullback * factor z D.w.pullback A.D.toLevi ≠ 0}

namespace Comparison
variable {D} {m : Parameters b k} (H : D.Comparison m)

private theorem inverse {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V → W) (h : W → V) (a b : ℂ) (hne : a * b ≠ 0)
    (hf : ∀ x, h (f x) = (b * a) • x) (hh : ∀ y, f (h y) = (a * b) • y) :
    Function.Bijective f := by
  constructor
  · intro x y he
    apply smul_right_injective V ((mul_comm b a).trans_ne hne)
    exact (hf x).symm.trans ((congrArg h he).trans (hf y))
  · intro y
    exact ⟨h ((a*b)⁻¹ • y), (hh _).trans (smul_inv_smul₀ hne y)⟩

include H in
theorem frequent : ∃ᶠ p in 𝓝 m, Nonempty ((A.induced p).act.Equiv (B.induced p).act) := by
  obtain ⟨U,ou,du,hu⟩ := H.product _ H.source _ H.target
  obtain ⟨V,ov,dv,hv⟩ := H.product _ H.target _ H.source
  intro hn
  obtain ⟨s,hs,os,h0⟩ := mem_nhds_iff.mp (H.tends.eventually hn)
  obtain ⟨x,hxs,hxu⟩ := du.inter_open_nonempty s os ⟨0,h0⟩
  obtain ⟨y,hys,hyv⟩ := dv.inter_open_nonempty _ (os.inter ou) ⟨x,hxs,hxu⟩
  obtain ⟨z,hzs,hnz⟩ := H.regular.inter_open_nonempty _ ((os.inter ou).inter ov) ⟨y,hys,hyv⟩
  have bij := inverse (H.J z P Q) (H.J z Q P) _ _ hnz (hu z hzs.1.2) (hv z hzs.2)
  apply hs hzs.1.1
  exact ⟨((H.J z P Q).ofBijective bij).trans
    ((D.w.transports_pullback.conjugator.left (A.mixedRep (H.line z))).trans
      (D.targetEquiv (H.line z)))⟩
end Comparison
end Series.WeylChange

namespace Series
variable (P : Series.{g,max g r,0} (Parameters b k) K)

theorem smooth_finite (h : P.A.HasFiniteLength)
    (hi : SmoothRep.PreservesFiniteLength
      (normalizedInductionFunctor.{g,max g r} P.D.split P.D.closed)) (p : Parameters b k) :
    (P.smooth p).HasFiniteLength :=
  hi (P.twisted p) (SmoothRep.twistFunctor_preservesFiniteLength (P.χ p).val.toMonoidHom
    (Plancherel.unramifiedCharacter_isOpen_ker P.ν (P.χ p)) P.A h)
end Series

namespace Mixed.IntegralDiagram
variable [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G]
    [BorelSpace G] (Y : IntegralDiagram.{g,max g r} b k K) (e : Fin k → ℝ)
local notation "m₀" => exponents b e 0

/-- The factor calculation works for any equivalent model of the
sorted induction, in particular the one obtained by induction in stages. -/
theorem factors (R : Y.upper.Presentations e)
    (J : Y.reorder.change.Comparison m₀)
    {T : SmoothRep.{0,g,max g r} ℂ G}
    (E : T.representation.Equiv (Y.P₂.induced m₀).act)
    (h : (Y.P₁.smooth m₀).HasFiniteLength) :
    HaveSameJordanHolderFactors T.obj (Y.P₁.smooth m₀).obj :=
  R.reorderFactors (A := T) J.frequent E (Or.inr h)
end Mixed.IntegralDiagram
end Langlands.Endoscopy.CoTempered.MainDiagram

open CategoryTheory AlgebraicGeometry MeasureTheory Filter _root_.Topology
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open BlockOrders

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]

variable (D : Frame B) (hG : IsConnectedReductive G) (π : SmoothRep.{0,u,max u v} ℂ (rationalPoints M))
    (C : FlagCompact G) {s : Fin N → ℤ} (r : FlagRanks labels s)
local notation "L" => (D.node hG π r).series C

/-- The finite length theorem for dynamic induction applies to the
actual flag, with every unramified twist of the given Levi module. -/
theorem finite (h : π.HasFiniteLength) (p : Parameters b k) : ((L).smooth p).HasFiniteLength := by
  let χ := CommGroupScheme.groupHom (B.direction r) ≫ a ≫ j
  let Z := B.model hG r
  let T := B.presentation hG r
  have hp : (L).D.P = (Dynamic.parabolic χ).rationalPoints := by
    change (SubgroupFunctor.range Z.p).rationalPoints = _
    rw [Z.parabolic_rep.2]
  have hm : (L).D.M = (Dynamic.centralizer χ).rationalPoints := by
    change (SubgroupFunctor.range (Z.l ≫ Z.p)).rationalPoints = _
    rw [Z.comp, (B.centralizer hG r).2]
  have hn : (L).D.N = (Dynamic.unipotent χ).rationalPoints := by
    change (SubgroupFunctor.range (T.radicalHom ≫ Z.p)).rationalPoints = _
    rw [Dynamic.range_comp_radical_eq_unipotent_of_reductive_centralizer χ Z.parabolic_rep
      (B.centralizer hG r) Z.levi.isConnectedReductive T.leviSubgroup_isGeometricUnipotentRadical_radicalHom]
  have hc : IsClosed ((Dynamic.unipotent χ).rationalPoints : Set (rationalPoints G)) :=
    hn ▸ (L).D.closed
  apply (L).smooth_finite (B.finiteLength hG r D.δ π h)
  exact normalizedInductionFunctor_preservesFiniteLength_of_eq _ _
    (dynamic_isSemidirectDecomposition χ (Over.mk (𝟙 _))) hc hp hm hn
    (dynamicInductionFiniteLength F G hG χ hc)

namespace Rectangle
variable {D hG π C} {e : Fin k → ℝ} {pos : ∀ i, 0 < e i} {inj : Function.Injective e}
  (H : Rectangle.{u,max u v,w} D hG π C e pos inj)
local notation "R₁" => (FlagRanks.Pair.middle labels e pos inj).source

include H in
theorem middle_finite (p : Parameters b k) :
    (H.diagram.P₁.smooth p).HasFiniteLength := by
  have h := Frame.finite.{u,v} D hG π C (R₁) H.length p
  exact h

local notation "m₁" => exponents b e 0

theorem factors (R : H.diagram.upper.Presentations e)
    (J : H.diagram.reorder.change.Comparison m₁)
    {T : SmoothRep.{0,u,max u v} ℂ (rationalPoints G)}
    (E : T.representation.Equiv (H.diagram.P₂.induced m₁).act) :
    HaveSameJordanHolderFactors T.obj (H.diagram.P₁.smooth m₁).obj := by
  have hf := middle_finite.{u,v,w} H (m₁)
  exact IntegralDiagram.factors.{u,v} H.diagram e R J (T := T) E hf

end Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame
