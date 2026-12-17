import Langlands.GroupScheme.Loop.SpringerAction
import Langlands.GroupScheme.Multiplicative
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Langlands.GroupScheme.TorsorTwistProof

/-! # Centralizer comparisons on a fixed invariant fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SpringerDatum

open FppfTorsor TwistBaseChange

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} {D : SpringerDatum G}
  {C : Over (Spec (CommRingCat.of (PowerSeries k)))} {χ : D.V ⟶ C}

/-- The invariant morphism is constant along the orbits of the structure group. -/
def Invariant (D : SpringerDatum G) {C : Over (Spec (CommRingCat.of (PowerSeries k)))}
    (χ : D.V ⟶ C) : Prop :=
  ∀ {W : Over (Spec (CommRingCat.of (PowerSeries k)))} (g : W ⟶ G.X) (z : W ⟶ D.V),
    (g • z) ≫ χ = z ≫ χ

/-- Constancy of the invariant of a Springer section over the entire disc. -/
theorem Sections.invariant [IsSeparated C.hom] (hi : D.Invariant χ) {x : Framed G A}
    (s : D.Sections x) {W : Over (discSpec A).left} (p : W ⟶ x.P.X) :
    SectionMap.value s.val p ≫ χ = toUnit _ ≫ D.gamma ≫ χ := by
  let b := (discSpec A).hom
  let Y := (Over.pullback b).obj C
  have : IsSeparated Y.hom := inferInstanceAs (IsSeparated (pullback.snd C.hom b))
  have : Flat x.P.X.hom := x.P.flat
  let v : (Over.map b).obj x.P.X ⟶ C := SectionMap.value s.val (𝟙 x.P.X) ≫ χ
  let c : (Over.map b).obj x.P.X ⟶ C := toUnit _ ≫ D.gamma ≫ χ
  have hv {Z : Over (discSpec A).left} (q : Z ⟶ x.P.X) :
      point b C Z (q ≫ (point b C x.P.X).symm v) = SectionMap.value s.val q ≫ χ := by
    rw [(Over.mapPullbackAdj b).homEquiv_naturality_left_symm]
    simp only [v, Equiv.apply_symm_apply, ← Category.assoc, ← SectionMap.value_comp,
      Category.comp_id]
  have hc {Z : Over (discSpec A).left} (q : Z ⟶ x.P.X) :
      point b C Z (q ≫ (point b C x.P.X).symm c) = toUnit _ ≫ D.gamma ≫ χ := by
    rw [(Over.mapPullbackAdj b).homEquiv_naturality_left_symm]
    simp only [c, Equiv.apply_symm_apply, comp_toUnit_assoc]
  have eq : (point b C x.P.X).symm v = (point b C x.P.X).symm c := by
    apply Framed.ext_on_puncture (Y := Y)
    intro Z t q
    apply (point b C Z).injective
    rw [hv, hc]
    obtain ⟨g, hg, -⟩ := x.P.simplyTransitive (t ≫ x.frame) q
    rw [← hg, SectionMap.value_smul, hi, SectionMap.value_comp, s.property,
      comp_toUnit_assoc, Category.assoc]
  rw [← hv, ← hc p, eq]

/-- A family of homomorphisms from a group on the disc to the stabilizers
on the invariant fibre through the reference section. -/
structure CentralizerFamily (D : SpringerDatum G)
    (J : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    {C : Over (Spec (CommRingCat.of (PowerSeries k)))} (χ : D.V ⟶ C) where
  invariant : D.Invariant χ
  eval : ∀ {W : Over (Spec (CommRingCat.of (PowerSeries k)))} (z : W ⟶ D.V),
    z ≫ χ = toUnit _ ≫ D.gamma ≫ χ → (W ⟶ J.X) →* (W ⟶ G.X)
  fixes : ∀ {W : Over (Spec (CommRingCat.of (PowerSeries k)))} (z : W ⟶ D.V)
    (hz : z ≫ χ = toUnit _ ≫ D.gamma ≫ χ) (j : W ⟶ J.X), eval z hz j • z = z
  natural : ∀ {W U : Over (Spec (CommRingCat.of (PowerSeries k)))} (t : U ⟶ W)
    (z : W ⟶ D.V) (hz : z ≫ χ = toUnit _ ≫ D.gamma ≫ χ)
    (hz' : (t ≫ z) ≫ χ = toUnit _ ≫ D.gamma ≫ χ) (j : W ⟶ J.X),
    eval (t ≫ z) hz' (t ≫ j) = t ≫ eval z hz j
  conjugate : ∀ {W : Over (Spec (CommRingCat.of (PowerSeries k)))} (g : W ⟶ G.X)
    (z : W ⟶ D.V) (hz : z ≫ χ = toUnit _ ≫ D.gamma ≫ χ)
    (hz' : (g • z) ≫ χ = toUnit _ ≫ D.gamma ≫ χ) (j : W ⟶ J.X),
    eval (g • z) hz' j = g * eval z hz j * g⁻¹

namespace CentralizerFamily

variable (F : D.CentralizerFamily J χ)

private theorem eval_eq {W : Over (Spec (CommRingCat.of (PowerSeries k)))}
    {z z' : W ⟶ D.V} (e : z = z') (hz : z ≫ χ = toUnit _ ≫ D.gamma ≫ χ)
    (hz' : z' ≫ χ = toUnit _ ≫ D.gamma ≫ χ) : F.eval z hz = F.eval z' hz' := by
  subst z'; rfl

private def specializes (W : Over (Spec (CommRingCat.of (PowerSeries k)))) :=
  F.eval (toUnit W ≫ D.gamma) (Category.assoc _ _ _)

private theorem specializes_natural : ∀ {W U : Over (Spec (CommRingCat.of (PowerSeries k)))}
    (t : U ⟶ W) (j : W ⟶ J.X), F.specializes U (t ≫ j) = t ≫ F.specializes W j := by
    intro W U t j
    have e : t ≫ toUnit W ≫ D.gamma = toUnit U ≫ D.gamma := comp_toUnit_assoc _ _
    have h : (t ≫ toUnit W ≫ D.gamma) ≫ χ = toUnit U ≫ D.gamma ≫ χ := by
      rw [e, Category.assoc]
    exact (congrArg (fun m : (U ⟶ J.X) →* (U ⟶ G.X) => m (t ≫ j))
      (F.eval_eq e.symm (Category.assoc _ _ _) h)).trans (F.natural t _ (Category.assoc _ _ _) h j)

/-- Specialize the comparison to the reference section. -/
def hom : J ⟶ G := homOfPoints F.specializes F.specializes_natural

theorem hom_fixes : D.Fixes F.hom := by
  intro W j
  rw [hom, comp_homOfPoints _ F.specializes_natural]
  exact F.fixes _ _ j

/-- Restriction along a map of integral group models. -/
def restrict {L : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} (i : L ⟶ J) :
    D.CentralizerFamily L χ where
  invariant := F.invariant
  eval z h := (F.eval z h).comp
    { toFun := fun j => j ≫ i.hom.hom
      map_one' := by rw [MonObj.one_comp]
      map_mul' := by intro j j'; rw [MonObj.mul_comp] }
  fixes _ _ _ := F.fixes _ _ _
  natural t z hz hz' j := by
    change F.eval _ hz' ((t ≫ j) ≫ i.hom.hom) = _
    rw [Category.assoc, F.natural]
    rfl
  conjugate _ _ _ _ _ := F.conjugate _ _ _ _ _

theorem restrict_hom {L : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))} (i : L ⟶ J) :
    (F.restrict i).hom = i ≫ F.hom := by
  apply hom_ext_points
  intro W j
  rw [Grp.comp_hom_hom, ← Category.assoc, hom, hom,
    comp_homOfPoints _ (F.restrict i).specializes_natural, comp_homOfPoints _ F.specializes_natural]
  rfl

section Action

variable {S : Scheme.{u}} {H K : GroupScheme S} (P : FppfTorsor K)
  (φ : ∀ {W : Over S}, (W ⟶ P.X) → (W ⟶ H.X) →* (W ⟶ K.X))

private def applyInv {W : Over S} (h : W ⟶ H.X) (p : W ⟶ P.X) : W ⟶ P.X :=
  (φ p h)⁻¹ • p

variable (hn : ∀ {W U : Over S} (t : U ⟶ W) (p : W ⟶ P.X) (h : W ⟶ H.X),
    φ (t ≫ p) (t ≫ h) = t ≫ φ p h)
  (hg : ∀ {W : Over S} (g : W ⟶ K.X) (p : W ⟶ P.X) (h : W ⟶ H.X),
    φ (g • p) h = g * φ p h * g⁻¹)

include hg in
private theorem applyInv_commute {W : Over S} (h : W ⟶ H.X) (g : W ⟶ K.X)
    (p : W ⟶ P.X) : applyInv P φ h (g • p) = g • applyInv P φ h p := by
  unfold applyInv
  rw [hg, mul_inv_rev, inv_inv, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]

include hn in
private theorem applyInv_lift {W : Over S} (h : W ⟶ H.X) (p : W ⟶ P.X) :
    lift h p ≫ applyInv P φ (fst _ _) (snd _ _) = applyInv P φ h p := by
  unfold applyInv
  rw [ModObj.comp_smul, GrpObj.comp_inv, ← hn, lift_snd, lift_fst]

@[instance_reducible] private def invAction (hn : ∀ {W U : Over S} (t : U ⟶ W) (p : W ⟶ P.X) (h : W ⟶ H.X),
    φ (t ≫ p) (t ≫ h) = t ≫ φ p h)
    (hg : ∀ {W : Over S} (g : W ⟶ K.X) (p : W ⟶ P.X) (h : W ⟶ H.X),
    φ (g • p) h = g * φ p h * g⁻¹) : SchemeAction H P.X := by
  refine schemeActionOfPointLaws (H := H) (applyInv P φ (fst _ _) (snd _ _)) ?_ ?_
  · intro W p
    rw [applyInv_lift P φ hn, applyInv, map_one, inv_one, one_smul]
  · intro W h i p
    rw [applyInv_lift P φ hn, applyInv_lift P φ hn, applyInv_lift P φ hn]
    change applyInv P φ (h * i) p = applyInv P φ h ((φ p i)⁻¹ • p)
    rw [applyInv_commute P φ hg, applyInv, map_mul, mul_inv_rev, mul_smul]
    rfl

private theorem invAction_act {W : Over S} (h : W ⟶ H.X) (p : W ⟶ P.X) :
    (invAction P φ hn hg).act h p = applyInv P φ h p :=
  applyInv_lift P φ hn h p

end Action

variable [IsSeparated C.hom] {x : Framed G A} (s : D.Sections x)

/-- Evaluate the comparison at a section, in coordinates given by a point of the torsor. -/
def operator {W : Over (discSpec A).left} (p : W ⟶ x.P.X) :
    (W ⟶ (discGroup J A).X) →* (W ⟶ (discGroup G A).X) :=
  (baseChangePointsEquiv (discSpec A).hom G W).symm.toMonoidHom.comp
    ((F.eval (SectionMap.value s.val p) (s.invariant F.invariant p)).comp
      (baseChangePointsEquiv (discSpec A).hom J W).toMonoidHom)

private theorem operator_spec {W : Over (discSpec A).left} (p : W ⟶ x.P.X)
    (j : W ⟶ (discGroup J A).X) :
    baseChangePointsEquiv (discSpec A).hom G W (F.operator s p j) =
      F.eval (SectionMap.value s.val p) (s.invariant F.invariant p)
        (baseChangePointsEquiv (discSpec A).hom J W j) :=
  (baseChangePointsEquiv (discSpec A).hom G W).apply_symm_apply _

private theorem operator_natural {W U : Over (discSpec A).left} (t : U ⟶ W)
    (p : W ⟶ x.P.X) (j : W ⟶ (discGroup J A).X) :
    F.operator s (t ≫ p) (t ≫ j) = t ≫ F.operator s p j := by
  apply (baseChangePointsEquiv (discSpec A).hom G U).injective
  rw [F.operator_spec, baseChangePointsEquiv_naturality, baseChangePointsEquiv_naturality,
    F.operator_spec]
  have e := SectionMap.value_comp s.val t p
  have h := s.invariant F.invariant (t ≫ p)
  rw [e] at h
  rw [F.eval_eq e _ h, F.natural]

private theorem operator_conjugate {W : Over (discSpec A).left} (g : W ⟶ (discGroup G A).X)
    (p : W ⟶ x.P.X) (j : W ⟶ (discGroup J A).X) :
    F.operator s (g • p) j = g * F.operator s p j * g⁻¹ := by
  apply (baseChangePointsEquiv (discSpec A).hom G W).injective
  rw [F.operator_spec, map_mul, map_mul, map_inv, F.operator_spec]
  have e := SectionMap.value_smul s.val g p
  have h := s.invariant F.invariant (g • p)
  rw [e] at h
  rw [F.eval_eq e _ h, F.conjugate]
  rfl

private theorem operator_frame {W : Over (discSpec A).left} (j : W ⟶ (discGroup J A).X)
    (t : W ⟶ Over.mk (puncture A).left) :
    F.operator s (t ≫ x.frame) j = j ≫ ((baseChange (discSpec A).hom).map F.hom).hom.hom := by
  apply (baseChangePointsEquiv (discSpec A).hom G W).injective
  rw [F.operator_spec, baseChangePointsEquiv_comp, hom, comp_homOfPoints _ F.specializes_natural]
  have e : SectionMap.value s.val (t ≫ x.frame) = toUnit _ ≫ D.gamma := by
    rw [SectionMap.value_comp, s.property, comp_toUnit_assoc]
  rw [F.eval_eq e _ (Category.assoc _ _ _)]
  rfl

/-- The integral action at a torsor with section uses the inverse of the
comparison value in the coordinates of each torsor point. -/
def integralAction : Framed.IntegralAction F.hom x where
  action := invAction x.P (F.operator s) (F.operator_natural s) (F.operator_conjugate s)
  commute := by
    intro W h g p
    rw [invAction_act, invAction_act]
    exact applyInv_commute _ _ (F.operator_conjugate s) _ _ _
  frame := by
    intro W j t
    rw [invAction_act, applyInv, F.operator_frame]

theorem hom_extends : D.Extends F.hom := by
  intro B y v
  exact ⟨F.integralAction v⟩

variable [IsCommMonObj J.X] [IsAffineHom J.X.hom] [Flat J.X.hom]
  [LocallyOfFinitePresentation J.X.hom] [IsAffineHom G.X.hom] [IsSeparated D.V.hom]

/-- The local Picard action on the locus defined by any image condition,
in particular on the whole fibre and its regular part. -/
@[instance_reducible]
def action (U : Set D.V.left) (A : CommAlgCat.{u} k) :
    letI := Picard.commGroup twistedTorsorStatement J A
    MulAction (Grassmannian J A) ((D.locus U).toFunctor.obj A) :=
  Picard.mulAction twistedTorsorStatement (stable F.hom_fixes F.hom_extends U A)

end CentralizerFamily

end Langlands.GroupScheme.Loop.SpringerDatum
