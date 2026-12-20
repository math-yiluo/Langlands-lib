import Langlands.Endoscopy.Weighted.LocalRealization
import Langlands.Endoscopy.Weighted.LocalStabilizerChartProof
import Langlands.Endoscopy.Weighted.RestrictedChartProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.BruhatTits.MaximalProP.AvailableChamberMaximality
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # Common centralizer and ordinary measures in the induced local towers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie Langlands.AlgebraicGeometry.PointTopology
open InducedLieDiagram RationalLie
open scoped CategoryTheory.MonObj

universe a x y g u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {A : BasedDatum.{a,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {D : InducedLieDiagram.{a,x,y} r S} {E : Frames.{w} D}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ}

local notation "K" => SeparableClosure F

local instance realizationAffineExtension {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K)))

namespace InducedLieDiagram.LocalData

variable (X : LocalData E π)

private theorem haar (i : Occurring r S) (b : RegularParameter π (D.action i) (D.T i)) :
    T2Space (((X.U i).family.data b).G) ∧ ((X.U i).family.data b).dg.Regular ∧
      ((X.U i).family.data b).dg.IsMulRightInvariant := by
  let C := X.C i
  let : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  let : LocallyCompactSpace (rationalPoints C.G) := rationalPoint_locallyCompactSpace F C.G
  let : SecondCountableTopology (rationalPoints C.G) := rationalPoint_secondCountableTopology F C.G
  let : T2Space (rationalPoints C.G) := rationalPoint_t2Space F C.G
  let : MeasurableSpace (rationalPoints C.G) := borel _
  let : BorelSpace (rationalPoints C.G) := ⟨rfl⟩
  exact ⟨rationalPoint_t2Space F C.G, Measure.regular_haarMeasure (K₀ := compactUnit C.B),
    ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
      (BruhatTits.MaximalProP.rationalPoints_modularCharacter_eq_one C.redG) (groupHaar C.B)⟩

include X in
private theorem initialChart (b : RegularParameter π r S) (Z : ToralPoint A K)
    (hZ : toralOrbit S Z = b.val) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (e : A.X ≃ₗ[ℤ] geometricCharacters T),
      IsAffine T.X.left ∧ IsTorus T.toGrp ∧ ToralChart S r π.proj Z e := by
  let i := root r S
  let t := D.restrict i
  let M := (X.C i).M
  let p := extend K M ((X.U i).y (t.map b))
  let c := StableOrbit.rationalClass (Points K M) p ⟨1, by rw [one_smul]; exact p.property⟩
  obtain ⟨T, j, d, ha, hm, -, hd, -⟩ := localStabilizerChart (X.U i)
    (weylUnitCentralizer _ (X.C i).P.toSplitPinning) (t.map b) _ (t.map_rep hZ) c
  exact ⟨T, t.e.symm.trans d, ha, hm.1, t.chart hd⟩

private theorem identify (hw : IsUnit (Nat.card A.datum.weylGroup : K))
    (b : RegularParameter π r S) (Z : ToralPoint A K) (hZ : toralOrbit S Z = b.val)
    (hr : ToralRegular Z) (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) (e : A.X ≃ₗ[ℤ] geometricCharacters T) (he : ToralChart S r π.proj Z e)
    (i : Occurring r S) :
    Nonempty (((X.U i).family.data ((D.restrict i).map b)).TorusIdentifications T) := by
  refine ⟨fun c => Classical.choice ?_⟩
  let t := D.restrict i
  obtain ⟨U, j, d, _, hm, -, hd, h⟩ := localStabilizerChart (X.U i)
    (weylUnitCentralizer _ (X.C i).P.toSplitPinning) (t.map b) _ (t.map_rep hZ) c
  obtain ⟨f, -, -⟩ := he.existsUnique_iso hr hw hT hm.1 (t.chart hd)
  exact (h T f).nonempty

/-- Choose the initial chart for every parameter and use it for every
ordinary class at every descendant of the initial node. -/
theorem realize (hw : IsUnit (Nat.card A.datum.weylGroup : K)) :
    ∃ R : Realization.{u,u,u,0,w,u} D π, ∀ i, R.units i = (X.U i).family := by
  choose Z hz hr using fun b : RegularParameter π r S => b.property.1
  choose T e ha ht he using fun b => X.initialChart b (Z b) (hz b)
  let : ∀ b, IsAffine (T b).X.left := ha
  exact ⟨{
    units := fun i => (X.U i).family
    standard := fun i b => X.standard i b
    X := Z
    orbit := hz
    T := T
    affine := ha
    hT := ht
    e := e
    chart := he
    hausdorff := fun i b => (X.haar i b).1
    regular := fun i b => (X.haar i b).2.1
    right := fun i b => (X.haar i b).2.2
    ident := fun b i => Classical.choice
      (X.identify hw b (Z b) (hz b) (hr b) (T b) (ht b) (e b) (he b) i) }, fun _ => rfl⟩

end InducedLieDiagram.LocalData

theorem localRealization {A : BasedDatum.{a,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {D : InducedLieDiagram.{a,x,y} r S} {E : Frames.{w} D}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (X : LocalData E π) (Y : LocalData E π') :
    LocalRealizationStatement X Y := by
  intro hw hw'
  obtain ⟨R, hR⟩ := X.realize hw
  obtain ⟨R', hR'⟩ := Y.realize hw'
  refine ⟨R, R', hR, hR', D, R, R', rfl, rfl, fun i => ?_⟩
  exact ⟨E.V i, E.norm i, E.inner i, E.finite i, E.e i, X.C i, Y.C i, X.U i, Y.U i,
    hR i, hR' i, X.integral i, Y.integral i, X.quasi i, Y.quasi i,
    weylUnitCentralizer _ (X.C i).P.toSplitPinning, weylUnitCentralizer _ (Y.C i).P.toSplitPinning⟩

end Langlands.Endoscopy.Weighted
