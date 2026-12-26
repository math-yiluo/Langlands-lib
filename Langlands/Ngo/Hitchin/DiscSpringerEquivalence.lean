import Langlands.Ngo.Hitchin.DiscGrassmannian
import Langlands.Ngo.Hitchin.GerbeDiscSpringer
import Langlands.GroupScheme.Loop.SpringerCentralizer

/-! # Local Higgs modifications as a discrete Springer fibre -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscLoop
open DiscFrames TwistBaseChange
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

attribute [local instance] TwistBaseChange.action

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J' G' : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
  {u : (discSpec A).left ⟶ (family X S).left} {U : Over (family X S).left}
  (i : Over.mk ((puncture A).left ≫ u) ⟶ U) (θ : J' ⟶ G')

local notation "r₀" => HiggsFiber.restrictFixed U.hom a h
local notation "j₀" => inclusion A u
local notation "Z₀" => HiggsFiber.fieldSpace a χ h
local notation "G₀" => familyGroup X G S
local notation "Mods" => HiggsFiber.DiscModification P i j₀

namespace Coordinates.Fields
variable {E P i θ} {c : Coordinates E P i θ} {D : SpringerDatum G'} (Y : c.Fields D)

/-- The integral field of any local modification gives a Springer section. -/
def localSection (M : Mods) : D.Sections (c.pair M) := by
  refine ⟨Y.sectionMap M, ?_⟩
  change point (discSpec A).hom D.V _ (pairPoint i j₀ M c.p ≫ M.right.a.hom ≫ Y.map) = _
  have hp := pairPoint_value i j₀ M c.p
  rw [← Category.assoc, (point u Z₀ _).eq_symm_apply.mpr hp]
  exact Y.reference

/-- The point of the local Springer fibre attached to a modification. -/
def springerClass (M : Mods) : D.fibre.toFunctor.obj A :=
  ⟨Quotient.mk _ (c.pair M), (D.mem_fibre_iff _).mpr ⟨Y.localSection M⟩⟩

section Arrows
variable [Mono Y.map] [IsSeparated D.V.hom]

include Y in
private theorem preserves_field {M N : Mods} (v : M.right.P ⟶ N.right.P)
    (hv : pairPoint i j₀ M c.p ≫ v.iso.hom = pairPoint i j₀ N c.p) :
    v.iso.hom ≫ N.right.a.hom = M.right.a.hom := by
  have he : (Y.localSection N).transport (y := c.pair M) (v.changeGroup c.d) hv =
      Y.localSection M := (SpringerDatum.sectionUniqueness D (c.pair M)).elim _ _
  rw [← cancel_mono Y.map, Category.assoc]
  exact congrArg (fun z => z.val.hom) he

variable [hfl : Flat (familyGroup X G S).X.hom] [hlfp : LocallyOfFinitePresentation (familyGroup X G S).X.hom]
include hfl hlfp

/-- The framed class detects the arrows of the modification groupoid. -/
theorem springerClass_eq_iff (M N : Mods) :
    Y.springerClass M = Y.springerClass N ↔ Nonempty (M ⟶ N) := by
  rw [Subtype.ext_iff]
  change (Quotient.mk _ (framed c.d M.right.P (pairPoint i j₀ M c.p)) : Grassmannian G' A) =
    Quotient.mk _ (framed c.d N.right.P (pairPoint i j₀ N c.p)) ↔ _
  rw [framed_eq_iff]
  constructor
  · rintro ⟨v, hv⟩
    let w : M.right ⟶ N.right := ⟨v, Y.preserves_field v hv⟩
    refine ⟨StructuredArrow.homMk w ?_⟩
    apply (pairTransitionEquiv (G := G₀) (Z := Z₀) i j₀ (A := (r₀).obj P) N.right c.p).injective
    apply Subtype.ext
    rw [pairTransitionEquiv_apply, pairTransitionEquiv_apply]
    change through i j₀ (I := ((r₀).obj P).P) (P := N.right.P)
      (M.hom.e ≫ (reindex G₀ j₀).map v) c.p = _
    rw [through_map]
    exact hv
  · rintro ⟨v⟩
    exact ⟨v.right.e, pairPoint_map i j₀ v c.p⟩

end Arrows

/-- The comparison embeds the fixed field space as the fibre of an invariant
through the reference point, tested on all schemes over the disc. -/
structure InvariantFibre {C' : Over (Spec (CommRingCat.of (PowerSeries k)))}
    (φ : D.V ⟶ C') : Prop where
  mono : Mono Y.map
  invariant : D.Invariant φ
  range : ∀ {W : Over (discSpec A).left} (z : W ⟶ (Over.pullback (discSpec A).hom).obj D.V),
    point (discSpec A).hom D.V _ z ≫ φ = toUnit _ ≫ D.gamma ≫ φ ↔
      ∃ y : W ⟶ (Over.pullback u).obj Z₀, y ≫ Y.map = z

variable {C' : Over (Spec (CommRingCat.of (PowerSeries k)))} {φ : D.V ⟶ C'}
    {Y} (bY : Y.InvariantFibre φ) [IsSeparated C'.hom]

include bY in
private theorem lift_section {x : Framed G' A} (s : D.Sections x) :
    ∃ y : (x.P.changeGroup c.d.symm).EquivariantMap ((Over.pullback u).obj Z₀),
      y.hom ≫ Y.map = s.val.hom := by
  have := bY.mono
  have h := s.invariant bY.invariant (𝟙 x.P.X)
  change point (discSpec A).hom D.V _ (𝟙 _ ≫ s.val.hom) ≫ φ = _ at h
  rw [Category.id_comp] at h
  obtain ⟨y, hy⟩ := (bY.range _).mp h
  refine ⟨⟨y, ?_⟩, hy⟩
  intro T g q
  have hd : c.d.hom.hom.hom ≫ c.d.inv.hom.hom = 𝟙 ((baseChange u).obj G₀).X :=
    ((Grp.forget _).mapIso c.d).hom_inv_id
  have hq := Y.equivariant (g ≫ c.d.hom.hom.hom) (q ≫ y)
  rw [Category.assoc g, hd, Category.comp_id] at hq
  rw [← cancel_mono Y.map, hq, Category.assoc, Category.assoc, hy,
    x.P.changeGroup_smul c.d.symm]
  exact s.val.equivariant _ _


variable [hfl : Flat (familyGroup X G S).X.hom]
    [hlfp : LocallyOfFinitePresentation (familyGroup X G S).X.hom]

include bY hfl hlfp in
/-- Every point is represented by a modification. Recover the field using its
invariant and the transition using its value at the frame. -/
theorem InvariantFibre.surjective : Function.Surjective Y.springerClass := by
  have := bY.mono
  rintro ⟨z, hz⟩
  induction z using Quotient.inductionOn with | _ x =>
  obtain ⟨s⟩ := (D.mem_fibre_iff x).mp hz
  obtain ⟨y, hy⟩ := lift_section bY s
  let Q : QuotientObject.Fiber G₀ Z₀ (Over.mk u) := ⟨x.P.changeGroup c.d.symm, y⟩
  have hm : Matches i j₀ (A := (r₀).obj P) Q c.p x.frame := by
    unfold Matches
    apply (point u Z₀ _).eq_symm_apply.mp
    apply (cancel_mono Y.map).mp
    apply (point (discSpec A).hom D.V _).injective
    change point (discSpec A).hom D.V _ ((x.frame ≫ y.hom) ≫ Y.map) = _
    rw [Category.assoc, hy]
    exact s.property.trans Y.reference.symm
  obtain ⟨f, hf⟩ := (pairTransitionEquiv i j₀ (A := (r₀).obj P) Q c.p).surjective ⟨x.frame, hm⟩
  have he := congrArg Subtype.val hf
  rw [pairTransitionEquiv_apply] at he
  refine ⟨StructuredArrow.mk (Y := Q) f, Subtype.ext ?_⟩
  change (Quotient.mk _ (framed c.d Q.P (through i j₀ (I := ((r₀).obj P).P) (P := Q.P) f.e c.p)) :
    Grassmannian G' A) = _
  rw [he]
  exact framed_cancel c.d x

/-- The equivalence with the discrete category of Springer points in coordinates
identifying the invariant fibre. -/
def InvariantFibre.springerEquivalence [IsSeparated D.V.hom] [IsAffineHom G'.X.hom] :
    Mods ≌ Discrete (D.fibre.toFunctor.obj A) := by
  have := bY.mono
  refine discreteClasses Y.springerClass bY.surjective Y.springerClass_eq_iff ?_
  intro M N
  refine ⟨fun v w => StructuredArrow.hom_ext _ _ (QuotientObject.Hom.ext ?_)⟩
  exact framed_unique c.d _ _ v.right.e w.right.e (pairPoint_map i j₀ v c.p) (pairPoint_map i j₀ w c.p)

theorem InvariantFibre.springerEquivalence_obj [IsSeparated D.V.hom] [IsAffineHom G'.X.hom]
    (M : Mods) : (bY.springerEquivalence.functor.obj M).as = Y.springerClass M := rfl

end Coordinates.Fields
end Langlands.Ngo.Hitchin.DiscLoop
