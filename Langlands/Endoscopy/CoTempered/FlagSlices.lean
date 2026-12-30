import Langlands.Endoscopy.CoTempered.FlagDescent
import Langlands.Endoscopy.CoTempered.FlagSingle

/-! # The middle induction inside the outer Levi on both sides of the flag -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
open GenericIntertwining Aubert.General Jacquet.Localization
universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] {K : OpenSubgroup G}
  {P I : Series.{g,r,0} ℂ K}

/-- Subgroup tests for the middle flag, prior to taking any image. -/
structure Inside (P I : Series.{g,r,0} ℂ K) : Prop where
  flag : P.D.P ≤ I.D.P
  levi : P.D.M ≤ I.D.M
  radical : I.D.N ≤ P.D.N
  limit : IsLimitOfCompactSubgroups P.D.N

namespace Inside
variable (H : Inside P I)

abbrev outer := I.outerOfLimit P H.radical H.limit

def step : Refinement H.outer := I.refinementOfLimit P H.flag H.levi H.radical H.limit

abbrev moduleAt (s : ℂ) := H.step.inside (P.twisted s)

variable [SecondCountableTopology G]

def slice (s : ℂ) (x : G) : (P.induced s).Sec →ₗ[ℂ] H.moduleAt s :=
  H.step.slice (P.twisted s) x

theorem slice_apply (s : ℂ) (x : G) (m : I.D.M) (f : (P.induced s).Sec) :
    (H.slice s x f).1.1 m = ((H.outer.half m)⁻¹ : ℂˣ) • f.1.1 ((m : G) * x) := rfl

theorem slice_onto (s : ℂ) : Function.Surjective (H.slice s 1) :=
  H.step.slice_surjective (P.twisted s)

/-- Induce the quotient in the maximal Levi, using the canonical
transitivity isomorphism of the actual middle flag. -/
def quotient (s : ℂ) (q : (H.moduleAt s).representation.IntertwiningMap (I.family s)) :
    (P.induced s).act.IntertwiningMap (I.induced s).act :=
  (normalizedInductionMap H.outer.split H.outer.closedRadical q).comp
    (H.step.expand (P.twisted s)).toIntertwiningMap

theorem quotient_onto (s : ℂ) (q : (H.moduleAt s).representation.IntertwiningMap (I.family s))
    (hq : Function.Surjective q) : Function.Surjective (H.quotient s q) :=
  (LongImage.onto H.outer I.compact I.closed q hq).comp
    (H.step.expand (P.twisted s)).toLinearEquiv.surjective

theorem quotient_eval (s : ℂ) (q : (H.moduleAt s).representation.IntertwiningMap (I.family s))
    (f : (P.induced s).Sec) (x : G) : (H.quotient s q f).1.1 x = q (H.slice s x f) := rfl

variable {P' : Series.{g,r,0} ℂ K} {w : Lift I.D I.D} (H' : Inside P' (I.translate w))
  (d : (H'.moduleAt 0).representation.Equiv (H.moduleAt 0).representation)

/-- Induce the identification of the two inner standard modules. -/
def middle : (P'.induced 0).act.Equiv (P.induced 0).act :=
  (H'.step.expand (P'.twisted 0)).trans
    ((normalizedInductionEquivOfEquiv H.outer.split H.outer.closedRadical d).trans
      (H.step.expand (P.twisted 0)).symm)

theorem middle_slice (f : (P'.induced 0).Sec) (x : G) :
    H.slice 0 x (H.middle H' d f) = d (H'.slice 0 x f) := by
  let a := normalizedInductionEquivOfEquiv H.outer.split H.outer.closedRadical d
  have h := (H.step.expand (P.twisted 0)).apply_symm_apply (a (H'.step.expand (P'.twisted 0) f))
  exact congrArg (fun u : (normalizedInductionFunctor H.outer.split H.outer.closedRadical).obj
    (H.moduleAt 0) => u.1.1 x) h

end Inside
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries

namespace Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
open GenericIntertwining
universe u g
variable {F : Type u} [Field F] {n : ℕ} {G : Type g} [Group G] [TopologicalSpace G]
  {ρ : G →* GeneralLinear n F} {D E : Parabolic G} {b : Fin n → ℝ} {a : Fin n → ℤ}

theorem Blocks.middle_nested (h : Blocks ρ D a) (k : Blocks ρ E (middle b a)) :
    D.N ≤ E.N ∧ E.P ≤ D.P ∧ E.M ≤ D.M := by
  have refines (i j) (h : a i < a j) := (middle_lt b a i j).mpr (.inl h)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact (k.rad x).mpr fun i j e => refines i j ((h.rad x).mp hx i j e)
  · intro x hx
    exact (h.flag x).mpr fun i j e => (k.flag x).mp hx i j (refines j i e)
  · intro x hx
    apply (h.levi x).mpr
    intro i j e
    have hh := (k.levi x).mp hx i j e
    exact le_antisymm (le_of_not_gt fun t => (refines j i t).ne hh.symm)
      (le_of_not_gt fun t => (refines i j t).ne hh)

end Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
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
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

attribute [local instance] Wing.affine
variable (W : Wing B e) (δ : rationalCharacters W.M)
  (σ : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))
local notation "Z₀" => (Wing.node W hG δ σ).series C
local notation "w₁" => Wing.lift W D hG δ σ C
local notation "I₀" => (Z₀).singleLine
local notation "Y" => H.diagram.upper
local notation "Q₁" => FlagRanks.Pair.middle labels e pos inj

/-- Both sides have the same middle and outer point subgroups. Only
the characters and inducing actions change under the representative. -/
theorem middleFlags : UpperSeries.Inside ((Y).P₁.onLine e) (I₀) ∧
    UpperSeries.Inside ((Y).wP₁.onLine e) ((I₀).translate (w₁)) := by
  have := hG.connectedSpace
  have : Smooth (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.hom :=
    GeneralLinear.smoothStatement (Fin N) _
  have hc : IsClosedSubgroup ρ := HomImage.isClosedSubgroup_of_mono ρ
  have h := blocks_of_dynamic (I₀).D (wings labels) (B.scale e 0 1) hc (B.diagonal_wings e)
    (Wing.flag W hG δ σ C) (Wing.levi_eq W hG δ σ C) (Wing.radical W hG δ σ C)
  obtain ⟨hu,hp,hm⟩ := h.middle_nested (D.blocks hG π C (Q₁).source)
  have hn := (D.node hG π (Q₁).source).radicalLimit C
  exact ⟨⟨hp,hm,hu,hn⟩,⟨hp,hm,hu,hn⟩⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
