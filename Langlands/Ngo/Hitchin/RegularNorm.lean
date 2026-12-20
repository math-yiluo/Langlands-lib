import Langlands.Ngo.Hitchin.SplitNormMap

/-! # Testing a norm on the regular part of a split cover -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u v w d e f

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {a : Parameter X C A} {H : CommGroupScheme C.left}
  {Z : Scheme.{u}} {V W : Over (family X A).left}

namespace RegularTorusFrame

variable (rs) (ν : Z ⟶ (splitCameralCover X P π a).left)

/-- The inverse image of the regular locus in a scheme over the split cover. -/
abbrev regularPart : Z.Opens :=
  (ν ≫ (splitCameralCover X P π a).hom) ⁻¹ᵁ regularOpen X rs a

/-- The regular part viewed as a test scheme over the family. -/
abbrev regularTest : Over (family X A).left :=
  Over.mk ((regularPart rs ν).ι ≫ ν ≫ (splitCameralCover X P π a).hom)

/-- The tautological lift of this test to the scheme over the split cover. -/
def regularLift : regularTest rs ν ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom) :=
  Over.homMk (regularPart rs ν).ι rfl

/-- Both coordinates of the split cover restrict to the tautological frame. -/
def tautological : RegularTorusFrame rs π P ((Over.map a.left).obj (regularTest rs ν)) where
  b := (regularPart rs ν).ι ≫ ν ≫ splitCameralFst X P π a ≫ cameralLift X π a
  w := (regularPart rs ν).ι ≫ ν ≫ splitCameralSnd X P π a ≫ pullback.fst P.hom (family X A).hom
  toral := by
    simp only [Category.assoc, (cameral_isPullback X π a).w]
    rfl
  regular := by
    rintro _ ⟨z, rfl⟩
    exact z.property
  outer := by
    change _ = ((regularPart rs ν).ι ≫ ν ≫ (splitCameralCover X P π a).hom) ≫ a.left ≫ C.hom
    rw [Over.w a, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, pullback.condition]
    exact congrArg (fun f => (regularPart rs ν).ι ≫ ν ≫ f ≫ (family X A).hom)
      (splitCameral_isPullback X P π a).w.symm |>.trans (by simp only [Category.assoc]; rfl)

variable {rs ν}

theorem factor_regular (S : RegularTorusFrame rs π P ((Over.map a.left).obj W))
    (l : W ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom))
    (hl : l.left ≫ ν = S.splitPoint X a) :
    ∃ f : W ⟶ regularTest rs ν, f ≫ regularLift rs ν = l ∧
      (tautological rs ν).restrict ((Over.map a.left).map f) = S := by
  have hw : l.left ≫ ν ≫ (splitCameralCover X P π a).hom = W.hom := Over.w l
  have hr : Set.range l.left ⊆ Set.range (regularPart rs ν).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change (l.left ≫ ν ≫ (splitCameralCover X P π a).hom) z ∈ regularOpen X rs a
    rw [hw]
    exact S.regular ⟨z, rfl⟩
  let g := IsOpenImmersion.lift (regularPart rs ν).ι l.left hr
  have hg : g ≫ (regularPart rs ν).ι = l.left := IsOpenImmersion.lift_fac _ _ _
  let f : W ⟶ regularTest rs ν := Over.homMk g (by
    change g ≫ (regularPart rs ν).ι ≫ _ = W.hom
    rw [← Category.assoc, hg, hw])
  refine ⟨f, ?_, ?_⟩
  · ext1
    exact hg
  · obtain ⟨_, ht, hp⟩ := S.splitPoint_spec X a
    cases S
    simp only [restrict, tautological, Over.map_map_left, f, Over.homMk_left,
      RegularTorusFrame.mk.injEq]
    constructor
    · rw [← Category.assoc, hg, ← Category.assoc, hl, ht]
    · rw [← Category.assoc, hg, ← Category.assoc, hl, hp]

end RegularTorusFrame

namespace UnitRestriction

open RegularTorusFrame MarkedModification

variable {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {L : Type d} {M : Type e} [AddCommGroup M] {N : Type f} [AddCommGroup N]
  {p : Z ⟶ (family X A).left} {J K : CommGroupScheme (family X A).left}
  (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
  (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (R : RootDatum L M N)
  (ρ : Representation ℤ G N) (F : RegularTorusChart rs π P H M)
  (S : RegularTorusFrame rs π P ((Over.map a.left).obj V)) (l : V ⟶ Over.mk p)
  (q : K ⟶ centralizer X H a)

theorem comp_eq_normAt (hq : (GroupScheme.baseChange V.hom).map (CommGroupScheme.groupHom q) =
    E.splitNormMap σ D b R ρ F S l) (h : W ⟶ V) (y : W ⟶ K.X) :
    y ≫ (CommGroupScheme.groupHom q).hom.hom =
      E.normAt σ D b R ρ F (S.restrict ((Over.map a.left).map h)) (h ≫ l) y := by
  obtain ⟨U, ⟨⟩, u⟩ := W
  obtain ⟨g, _, hg⟩ := h
  change U ⟶ V.left at g
  change g ≫ V.hom = u at hg
  subst u
  let t := Over.mk g
  let z := (baseChangePointsEquiv V.hom K.toGrp t).symm y
  have hz : baseChangePointsEquiv V.hom K.toGrp t z = y := MulEquiv.apply_symm_apply _ _
  have e : baseChangePointsEquiv V.hom (centralizer X H a).toGrp t
      (z ≫ ((GroupScheme.baseChange V.hom).map (CommGroupScheme.groupHom q)).hom.hom) =
      baseChangePointsEquiv V.hom K.toGrp t z ≫ (CommGroupScheme.groupHom q).hom.hom :=
    (Over.mapPullbackAdj V.hom).homEquiv_naturality_right_symm _ _
  rw [hq, splitNormMap_points, hz] at e
  exact e.symm

section Regular

variable {ν : Z ⟶ (splitCameralCover X P π a).left}
  (E' : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J)
  (τ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))

/-- The norm over the regular part, with both coordinates supplied by the split cover. -/
def regularNormMap :
    (GroupScheme.baseChange (regularTest rs ν).hom).obj K.toGrp ⟶
      (GroupScheme.baseChange (regularTest rs ν).hom).obj (centralizer X H a).toGrp :=
  E'.splitNormMap τ D b R ρ F (tautological rs ν) (regularLift rs ν)

/-- Agreement with the tautological norm gives the product formula on every
test with a compatible lift. -/
theorem isNormChart_of_regular
    (hq : (GroupScheme.baseChange (regularTest rs ν).hom).map (CommGroupScheme.groupHom q) =
      E'.regularNormMap D b R ρ F τ)
    (m : W ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom))
    (S' : RegularTorusFrame rs π P ((Over.map a.left).obj W))
    (hm : m.left ≫ ν = S'.splitPoint X a) :
    E'.IsNormChart D b R ρ q (F.chart X a W S')
      (deckSheet τ (V := W) (l := m.left) (Over.w m)) := by
  obtain ⟨h, hh, he⟩ := S'.factor_regular m hm
  intro y χ
  have e := E'.comp_eq_normAt τ D b R ρ F (tautological rs ν) (regularLift rs ν) q hq h y
  rw [hh, he] at e
  rw [e, normAt_chart]
  rfl

end Regular

end UnitRestriction
end Langlands.Ngo.Hitchin
