import Langlands.Ngo.Hitchin.LiftedParameter

/-! # Norms on a split overlap and the marked cocharacter formula -/

noncomputable section
universe u v w d e f
open CategoryTheory AlgebraicGeometry Representation
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {I : Type v} [Fintype I] {L : Type w} {M : Type d} [AddCommGroup M]
  {Γ : Type f} [Group Γ] [Fintype Γ]

namespace UnitRestriction

variable {N : Type e} [AddCommGroup N] {Z Y : Scheme.{u}} {p : Z ⟶ Y} {J K H : CommGroupScheme Y}
  (E : UnitRestriction p J) (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N)
  (R : RootDatum L M N) (ρ : Representation ℤ Γ N) (q : K ⟶ H) {V : Over Y}

/-- Pull a restricted unit back along one sheet over the test. -/
def sheetValue (a : V.left ⟶ ((Over.pullback p).obj V).left) :
    (V ⟶ J.X) →* Γ(V.left, ⊤)ˣ :=
  (Units.map a.appTop.hom.toMonoidHom).comp (E.points V).toMonoidHom

variable (ev : (V ⟶ H.X) ≃* (Multiplicative M →* Γ(V.left, ⊤)ˣ))
  (a : Γ → (V.left ⟶ ((Over.pullback p).obj V).left))

/-- The character formula for a norm on an overlap. It applies to all
sections of the power, with the lattice action on the basis vectors. -/
def IsNormChart : Prop :=
  ∀ (y : V ⟶ K.X) (χ : M),
    ev (y ≫ (CommGroupScheme.groupHom q).hom.hom) (Multiplicative.ofAdd χ) =
      ∏ h : Γ, ∏ i : I, E.sheetValue (a h) (y ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom) ^
        (R.toPerfPair χ (ρ h (b i)))

private lemma column_value (s : V.left ⟶ ((Over.pullback p).obj V).left)
    (g : V ⟶ J.X) (n : N) (i : I) :
    E.sheetValue s ((g ≫ (CommGroupScheme.groupHom (D.column b n)).hom.hom) ≫
      (CommGroupScheme.groupHom (D.proj i)).hom.hom) =
      E.sheetValue s g ^ (b.repr n i) := by
  rw [← comp_groupHom_comp, D.column_proj, comp_groupHom_zsmul,
    show (CommGroupScheme.groupHom (𝟙 J)).hom.hom = 𝟙 _ from rfl, Category.comp_id, map_zpow]

private lemma powers (u : Γ(V.left, ⊤)ˣ) (χ : M) (n : N) :
    ∏ i : I, (u ^ b.repr n i) ^ R.toPerfPair χ (b i) = u ^ R.toPerfPair χ n := by
  have hs : R.toPerfPair χ n = ∑ i, b.repr n i * R.toPerfPair χ (b i) := by
    conv_lhs => rw [← b.sum_repr n]
    simp only [map_sum, map_zsmul, zsmul_eq_mul, Int.cast_id]
  rw [hs]
  simp only [← zpow_mul]
  generalize (Finset.univ : Finset I) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

variable {E D b R ρ q ev a}

/-- A unit supported on the identity sheet gives the ordinary
cocharacter transition under the norm. -/
theorem IsNormChart.column (h : E.IsNormChart D b R ρ q ev a)
    (ha : ∀ i, i ≠ 1 → Disjoint (Set.range (a i)) (Set.range (a 1)))
    {u : Γ(V.left, ⊤)ˣ} {g : V ⟶ J.X}
    (hg : ExtendsByOne (a 1) u (E.points V g)) (n : N) :
    g ≫ (CommGroupScheme.groupHom (D.column b n ≫ q)).hom.hom = cocharacterTransition R ev u n := by
  apply (cocharacterTransition_eq_iff R ev u n _).mpr
  intro χ
  rw [comp_groupHom_comp, h]
  simp only [column_value]
  rw [Finset.prod_eq_single 1]
  · have he : E.sheetValue (a 1) g = u := Units.ext hg.on_image
    simpa only [he, map_one, Module.End.one_apply] using powers (V := V) b R u χ n
  · intro i _ hi
    have he : E.sheetValue (a i) g = 1 := Units.ext (hg.off_image _ (ha i hi))
    simp only [he, one_zpow, Finset.prod_const_one]
  · simp

open MarkedModification

/-- A norm chart whose identity sheet on the overlap extends over
the étale piece. The other sheets miss this one. -/
structure NormSheets (E : UnitRestriction p J) (D : PowerCoordinates J K I)
    (b : Module.Basis I ℤ N) (R : RootDatum L M N) (ρ : Representation ℤ Γ N) (q : K ⟶ H)
    (Q : ModificationSquare Y)
    (ev : (Q.K ⟶ H.X) ≃* (Multiplicative M →* Γ(Q.K.left, ⊤)ˣ)) where
  lift : Q.D.left ⟶ Z
  lift_comp : lift ≫ p = Q.D.hom
  openSheet : IsOpenImmersion (sheet lift_comp)
  sections : Γ → (Q.K.left ⟶ ((Over.pullback p).obj Q.K).left)
  section_fst : ∀ h, sections h ≫ Limits.pullback.fst Q.K.hom p = 𝟙 _
  identity : sections 1 = sheet (A := Q.K) (l := Q.j.left ≫ lift) (p := p)
    (by rw [Category.assoc, lift_comp, Over.w])
  disjoint : ∀ h, h ≠ 1 → Disjoint (Set.range (sections h)) (Set.range (sections 1))
  norm : E.IsNormChart D b R ρ q ev sections

/-- All cocharacter transitions in the given chart lift through the same
parameter of the restricted units. -/
theorem NormSheets.transitions [IsSeparated p] {Q : ModificationSquare Y}
    {ev : (Q.K ⟶ H.X) ≃* (Multiplicative M →* Γ(Q.K.left, ⊤)ˣ)}
    (A : E.NormSheets D b R ρ q Q ev) {k : Type u} [Field k]
    {z : Spec (.of k) ⟶ Y} [IsClosedImmersion z] (m : MarkedModification z Q) :
    ∃ g : Q.K ⟶ J.X, E.IsPointParameter Q g ∧ ∀ n : N,
      g ≫ (CommGroupScheme.groupHom (D.column b n ≫ q)).hom.hom =
        cocharacterTransition R ev m.u n := by
  have := A.openSheet
  obtain ⟨g, hg, hu⟩ := m.exists_pointParameter A.lift_comp E
  refine ⟨g, hg, fun n => A.norm.column A.disjoint ?_ n⟩
  rwa [A.identity]

end UnitRestriction

namespace MarkedModification

variable {S Y : Scheme.{u}} {z : S ⟶ Y} {Q : ModificationSquare Y} (m : MarkedModification z Q)

/-- A second marked square mapping to the first with the same overlap
unit after restriction. This permits shrinking the étale neighbourhood. -/
structure Refinement where
  square : ModificationSquare Y
  marked : MarkedModification z square
  openMap : square.U ⟶ Q.U
  etaleMap : square.D ⟶ Q.D
  overlapMap : square.K ⟶ Q.K
  left : square.i ≫ openMap = overlapMap ≫ Q.i
  right : square.j ≫ etaleMap = overlapMap ≫ Q.j
  unit_eq : Units.map overlapMap.left.appTop.hom.toMonoidHom m.u = marked.u

/-- The unchanged square as a refinement. -/
def refl : m.Refinement where
  square := Q
  marked := m
  openMap := 𝟙 _
  etaleMap := 𝟙 _
  overlapMap := 𝟙 _
  left := by simp
  right := by simp
  unit_eq := by ext; simp

variable {m}

theorem Refinement.modification (A : m.Refinement) {H : GroupScheme Y}
    {g : Q.K ⟶ H.X} {P : FppfTorsor H} (h : IsModification Q.i Q.j g P) :
    IsModification A.square.i A.square.j (A.overlapMap ≫ g) P := by
  obtain ⟨u, v, hv⟩ := h
  refine ⟨A.openMap ≫ u, A.etaleMap ≫ v, ?_⟩
  rw [← Category.assoc, ← Category.assoc, A.left, A.right,
    Category.assoc, Category.assoc, hv, ModObj.comp_smul]

end MarkedModification

section Marked

variable {B : Scheme.{u}} (X : Over B) {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {H : CommGroupScheme C.left}
  {N : Type u} [AddCommGroup N] (R : RootDatum L M N)
  (F : RegularTorusChart rs π P H M)
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B}
  (a : Parameter X C (Over.mk s)) (x : Over.mk s ⟶ X)
  (t : Spec (.of k) ⟶ T.left) (r : Spec (.of k) ⟶ P.left)

local notation "Hₐ" => centralizer X H a

namespace FramedModification

variable (A : FramedModification X rs π P a x t r) (U : A.D.Refinement)

/-- The character chart of a framed modification restricted to a refinement. -/
def refinedChart :
    (U.square.K ⟶ (Hₐ).X) ≃* (Multiplicative M →* Γ(U.square.K.left, ⊤)ˣ) :=
  F.chart X a U.square.K
    ((A.E.restrict ((Over.map a.left).map A.Q.j)).restrict ((Over.map a.left).map U.overlapMap))

theorem refined_values {n : N} {g : A.Q.K ⟶ (Hₐ).X}
    (hg : HasCocharacterValues X a x t r R F A n g) :
    U.overlapMap ≫ g = cocharacterTransition R (A.refinedChart X F a x t r U) U.marked.u n := by
  apply (cocharacterTransition_eq_iff R _ _ _ _).mpr
  intro χ
  let e := A.E.restrict ((Over.map a.left).map A.Q.j)
  let f := (Over.map a.left).map U.overlapMap
  have h := congrArg (Units.map U.overlapMap.left.appTop.hom.toMonoidHom) (hg χ)
  rw [map_zpow, U.unit_eq] at h
  exact (congrArg (fun v => F.ev (e.restrict f) v (Multiplicative.ofAdd χ))
    (baseChangePointsEquiv_naturality a.left H.toGrp U.overlapMap g)).trans
      ((F.natural e f (baseChangePointsEquiv a.left H.toGrp A.Q.K g) χ).trans h)

end FramedModification

set_option synthInstance.maxHeartbeats 120000

/-- Every framed square admits a refinement with the norm in the
restricted frame, with one sheet extending over the marked piece. -/
def HasMarkedNorm {B : Scheme.{u}} (X : Over B) {T C P : Over X.left}
    {rs : C.left.Opens} {π : T ⟶ C} {H : CommGroupScheme C.left}
    {N : Type u} [AddCommGroup N] (R : RootDatum L M N)
    (F : RegularTorusChart rs π P H M) {k : Type u} [Field k] {s : Spec (.of k) ⟶ B}
    (a : Parameter X C (Over.mk s)) (x : Over.mk s ⟶ X)
    (t : Spec (.of k) ⟶ T.left) (r : Spec (.of k) ⟶ P.left)
    {Z : Over (Spec (.of k))} (p : Z ⟶ Over.mk (projection X (Over.mk s)))
    {J K : CommGroupScheme (Over.mk (projection X (Over.mk s))).left}
    (E : UnitRestriction p.left J) (D : PowerCoordinates J K I)
    (b : Module.Basis I ℤ N) (ρ : Representation ℤ Γ N) (q : K ⟶ centralizer X H a) : Prop :=
  ∀ A : FramedModification X rs π P a x t r, ∃ U : A.D.Refinement,
    Nonempty (E.NormSheets D b R ρ q U.square (A.refinedChart X F a x t r U))

/-- Right exactness on components and the norm formula on refined
overlaps compute all marked classes in the cocharacter lattice quotient. -/
theorem HasMarkedNorm.computes {B : Scheme.{u}} {X : Over B} {T C P : Over X.left}
    {rs : C.left.Opens} {π : T ⟶ C} {H : CommGroupScheme C.left}
    {N : Type u} [AddCommGroup N] {R : RootDatum L M N}
    {F : RegularTorusChart rs π P H M} {k : Type u} [Field k] {s : Spec (.of k) ⟶ B}
    {a : Parameter X C (Over.mk s)} {x : Over.mk s ⟶ X}
    {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
    {Z : Over (Spec (.of k))} {p : Z ⟶ Over.mk (projection X (Over.mk s))}
    {J K W : CommGroupScheme (Over.mk (projection X (Over.mk s))).left}
    {E : UnitRestriction p.left J} {D : PowerCoordinates J K I}
    {b : Module.Basis I ℤ N} {ρ : Representation ℤ Γ N} {q : K ⟶ centralizer X H a}
    [IsSeparated X.hom] [IsAlgClosed k]
    [IsIntegral Z.left] [IsProper Z.hom] [SmoothOfRelativeDimension 1 Z.hom]
    [IsFinite p.left] [Flat p.left] [LocallyOfFinitePresentation p.left]
    [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom K.X.hom] [Smooth K.X.hom]
    [IsAffineHom W.X.hom] [Smooth W.X.hom]
    [IsAffineHom (centralizer X H a).X.hom] [Smooth (centralizer X H a).X.hom]
    (hm : HasMarkedNorm X R F a x t r p E D b ρ q)
    (C' : PowerCoordinates K W Γ)
    (i : Γ → (Z.left ⟶ Z.left)) [∀ h, IsIso (i h)] (hi : ∀ h, i h ≫ p.left = p.left)
    (he : (picardComponentsMap (Over.mk (projection X (Over.mk s))) q).ker =
      (picardComponentsMap (Over.mk (projection X (Over.mk s)))
          (D.differences b C' ρ fun h => E.deckMap (i h) (hi h))).range)
    (hs : Function.Surjective (picardComponentsMap (Over.mk (projection X (Over.mk s))) q)) :
    ComputesMarkedClasses X R F a x t r
      (cocharacterProjection ((E.modificationRelations p D b C' ρ i hi).equiv he hs)) := by
  have : IsClosedImmersion (mark X x ≫ projection X (Over.mk s)) := by
    rw [mark_projection]
    infer_instance
  have : IsClosedImmersion (mark X x) := IsClosedImmersion.of_comp _ (projection X (Over.mk s))
  intro A n g P hg hP
  obtain ⟨U, ⟨S⟩⟩ := hm A
  obtain ⟨v, hv, hvn⟩ := S.transitions U.marked
  have h := U.modification hP
  rw [A.refined_values X R F a x t r U hg, ← hvn n] at h
  exact E.class_projection p D b C' ρ i hi q he hs n hv h

end Marked
end Langlands.Ngo.Hitchin
