import Langlands.Ngo.Hitchin.UnitRestriction
import Langlands.Ngo.Hitchin.Regular
import Mathlib.AlgebraicGeometry.AffineSpace

/-! # Interpolation between two sections of the restriction of units -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.UnitRestriction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {X Y : Scheme.{u}} {p : X ⟶ Y} {J : CommGroupScheme Y} (E : UnitRestriction p J)
  {B T V : Over Y}

private abbrev funcs (p : X ⟶ Y) (T : Over Y) := Γ(((Over.pullback p).obj T).left, ⊤)

private abbrev pull (p : X ⟶ Y) (f : B ⟶ T) : funcs p T →+* funcs p B :=
  ((Over.pullback p).map f).left.appTop.hom

private theorem pull_comp (f : B ⟶ T) (g : T ⟶ V) (x : funcs p V) :
    pull p f (pull p g x) = pull p (f ≫ g) x := by
  simp only [pull, Functor.map_comp, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

private theorem unit_iff (R : Scheme.{u}) (x : Γ(R, ⊤)) :
    IsUnit x ↔ R.basicOpen x = ⊤ := by
  refine ⟨R.basicOpen_of_isUnit, fun h => ?_⟩
  apply RingedSpace.isUnit_of_isUnit_germ R.toRingedSpace
  intro r hr
  exact (RingedSpace.mem_basicOpen R.toRingedSpace x r hr).mp (show r ∈ R.basicOpen x by rw [h]; trivial)

variable [IsProper p]

/-- Parameters over which a function on the proper family is invertible everywhere. -/
def unitOpen (p : X ⟶ Y) [IsProper p] (T : Over Y)
    (x : Γ(((Over.pullback p).obj T).left, ⊤)) : T.left.Opens := by
  have : IsProper (Over.mk p).hom := ‹IsProper p›
  exact everywhereOpen (Over.mk p) (((Over.pullback p).obj T).left.basicOpen x)

/-- The unit open represents the condition that the pulled back function is invertible. -/
theorem range_unitOpen (f : B ⟶ T) (x : Γ(((Over.pullback p).obj T).left, ⊤)) :
    Set.range f.left ⊆ (unitOpen p T x : Set _) ↔
      IsUnit (((Over.pullback p).map f).left.appTop.hom x) := by
  change _ ↔ IsUnit (pull p f x)
  have : IsProper (Over.mk p).hom := ‹IsProper p›
  let W := ((Over.pullback p).obj T).left.basicOpen x
  have e : f.left ⁻¹ᵁ unitOpen p T x =
      everywhereOpen (Over.mk p) (((Over.pullback p).map f).left ⁻¹ᵁ W) :=
    (everywhereOpen_pullback (Over.mk p) W f).symm
  rw [unit_iff, show ((Over.pullback p).obj B).left.basicOpen (pull p f x) =
    ((Over.pullback p).map f).left ⁻¹ᵁ W from (Scheme.preimage_basicOpen_top _ _).symm]
  constructor
  · intro h
    apply top_unique
    intro z _
    let y := projection (Over.mk p) B z
    have hy : y ∈ f.left ⁻¹ᵁ unitOpen p T x := h ⟨y, rfl⟩
    rw [e, mem_everywhereOpen] at hy
    exact hy z rfl
  · rintro h _ ⟨y, rfl⟩
    change y ∈ f.left ⁻¹ᵁ unitOpen p T x
    rw [e, h, mem_everywhereOpen]
    exact fun _ _ => trivial

private theorem lift_open (f : B ⟶ T) (O : T.left.Opens) (h : Set.range f.left ⊆ O) :
    ∃ s : B ⟶ Over.mk (O.ι ≫ T.hom), s ≫ (Over.homMk O.ι : Over.mk (O.ι ≫ T.hom) ⟶ T) = f := by
  have h' : Set.range f.left ⊆ Set.range O.ι := by rwa [Scheme.Opens.range_ι]
  exact ⟨Over.homMk (IsOpenImmersion.lift O.ι f.left h') (by simp),
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

/-- An interpolation of two units as functions on an irreducible test
restricts to an interpolation by units on a preconnected open test. -/
private theorem restrict_interpolation [IrreducibleSpace T.left]
    (g : T ⟶ B) (s t : B ⟶ T) (hs : s ≫ g = 𝟙 B) (ht : t ≫ g = 𝟙 B)
    (x y : B ⟶ J.X) (z : funcs p T)
    (hx : pull p s z = (E.points B x).val) (hy : pull p t z = (E.points B y).val) :
    ∃ (V : Over Y) (_ : PreconnectedSpace V.left) (r : V ⟶ B) (i j : B ⟶ V) (w : V ⟶ J.X),
      i ≫ r = 𝟙 B ∧ j ≫ r = 𝟙 B ∧ i ≫ w = x ∧ j ≫ w = y := by
  let O := unitOpen p T z
  let V := Over.mk (O.ι ≫ T.hom)
  let f : V ⟶ T := Over.homMk O.ι
  have hz : IsUnit (pull p f z) := (range_unitOpen f z).mp (by
    change Set.range O.ι ⊆ (O : Set _)
    rw [Scheme.Opens.range_ι])
  obtain ⟨i, hi⟩ := lift_open s O ((range_unitOpen s z).mpr (hx ▸ (E.points B x).isUnit))
  obtain ⟨j, hj⟩ := lift_open t O ((range_unitOpen t z).mpr (hy ▸ (E.points B y).isUnit))
  let w := (E.points V).symm hz.unit
  have hw (k : B ⟶ V) : (E.points B (k ≫ w)).val = pull p (k ≫ f) z := by
    rw [E.natural, show E.points V w = hz.unit from MulEquiv.apply_symm_apply _ _]
    exact pull_comp k f z
  have : PreirreducibleSpace V.left := O.ι.isOpenEmbedding.preirreducibleSpace
  refine ⟨V, inferInstance, f ≫ g, i, j, w, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, show i ≫ f = s from hi, hs]
  · rw [← Category.assoc, show j ≫ f = t from hj, ht]
  · apply (E.points B).injective
    apply Units.ext
    rw [hw, show i ≫ f = s from hi, hx]
  · apply (E.points B).injective
    apply Units.ext
    rw [hw, show j ≫ f = t from hj, hy]

omit [IsProper p] in
private theorem pull_proj (f : B ⟶ T) (x : Γ(T.left, ⊤)) :
    pull p f ((projection (Over.mk p) T).appTop x) =
      (projection (Over.mk p) B).appTop (f.left.appTop x) := by
  have e := congrArg (fun g => g.appTop x) (family_isPullback (Over.mk p) f).w
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at e
  exact e

omit [IsProper p] in
private theorem pull_section (s : B ⟶ T) (g : T ⟶ B) (hs : s ≫ g = 𝟙 B) (x : funcs p B) :
    pull p s (pull p g x) = x := by
  rw [pull_comp, hs]
  simp [pull]
  rfl

include E in
/-- Any two sections on an irreducible test are obtained from one section
on a preconnected test by two sections of the same structure map. -/
theorem interpolate [IrreducibleSpace B.left] (x y : B ⟶ J.X) :
    ∃ (V : Over Y) (_ : PreconnectedSpace V.left) (r : V ⟶ B) (i j : B ⟶ V) (w : V ⟶ J.X),
      i ≫ r = 𝟙 B ∧ j ≫ r = 𝟙 B ∧ i ≫ w = x ∧ j ≫ w = y := by
  let L := 𝔸(PUnit; B.left)
  let T := Over.mk ((L ↘ B.left) ≫ B.hom)
  let g : T ⟶ B := Over.homMk (L ↘ B.left)
  let s (c : Γ(B.left, ⊤)) : B ⟶ T :=
    Over.homMk (AffineSpace.homOfVector (𝟙 B.left) (fun _ : PUnit => c)) (by
      change _ ≫ (𝔸(PUnit; B.left) ↘ B.left) ≫ B.hom = _
      simp)
  have hs (c) : s c ≫ g = 𝟙 B :=
    Over.OverMorphism.ext (AffineSpace.homOfVector_over _ _)
  let t : Γ(T.left, ⊤) := AffineSpace.coord B.left PUnit.unit
  have ht (c) : (s c).left.appTop t = c := AffineSpace.homOfVector_appTop_coord _ _ _
  let u : funcs p T := (projection (Over.mk p) T).appTop t
  let a := (E.points B x).val
  let b := (E.points B y).val
  have : IrreducibleSpace T.left := inferInstanceAs (IrreducibleSpace 𝔸(PUnit; B.left))
  refine E.restrict_interpolation g (s 0) (s 1) (hs 0) (hs 1) x y
    ((1 - u) * pull p g a + u * pull p g b) ?_ ?_
  · simp only [u, map_add, map_mul, map_sub, map_one, pull_proj, ht, map_zero, sub_zero,
      one_mul, zero_mul, add_zero, pull_section _ g (hs 0), a]
  · simp only [u, map_add, map_mul, map_sub, map_one, pull_proj, ht, sub_self,
      one_mul, zero_mul, zero_add, pull_section _ g (hs 1), b]

include E in
theorem connected_of_subsingleton [Subsingleton Y] [Nonempty Y] : ConnectedSpace J.X.left := by
  let s : Over.mk (𝟙 Y) ⟶ J.X := 1
  let o := s.left (Classical.arbitrary Y)
  have he : connectedComponent o = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    let b := J.X.left.fromSpecResidueField z
    let B := Over.mk (b ≫ J.X.hom)
    let t : B ⟶ Over.mk (𝟙 Y) := Over.homMk B.hom (Category.comp_id _)
    let y : B ⟶ J.X := Over.homMk b
    have : IrreducibleSpace B.left := inferInstanceAs (IrreducibleSpace (Spec (J.X.left.residueField z)))
    obtain ⟨V, hV, _, i, j, w, -, -, hi, hj⟩ := E.interpolate (t ≫ s) y
    let d : B.left := IsLocalRing.closedPoint (J.X.left.residueField z)
    have h₀ : o ∈ Set.range w.left := by
      refine ⟨i.left d, ?_⟩
      change (i ≫ w).left d = _
      rw [hi]
      exact congrArg s.left (@Subsingleton.elim Y ‹Subsingleton Y› (t.left d) (Classical.arbitrary Y))
    apply (isPreconnected_range w.left.continuous).subset_connectedComponent h₀
    refine ⟨j.left d, ?_⟩
    change (j ≫ w).left d = _
    rw [hj]
    exact J.X.left.fromSpecResidueField_apply z d
  rw [connectedSpace_iff_univ, ← he]
  exact isConnected_connectedComponent

include E in
/-- The restriction of units along a proper morphism, when represented,
has geometrically connected fibers. -/
theorem geometricallyConnected : GeometricallyConnected J.X.hom := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y => ?_⟩
  exact (E.baseChange (IsPullback.of_hasPullback p y)).connected_of_subsingleton

end Langlands.Ngo.Hitchin.UnitRestriction
