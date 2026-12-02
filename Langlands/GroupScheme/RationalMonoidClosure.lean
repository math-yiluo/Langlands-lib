import Langlands.GroupScheme.Absolute.RationalPointClosureSolvable
import Langlands.CategoryTheory.GroupObjectDescent
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_and_le_ker
import WeilConjectures.AlgebraicGeometry.GroupScheme.Reduced

/-! # The reduced closure of a monoid of rational points -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

private theorem homeomorph_image_eq_of_subset {T : Type u} [TopologicalSpace T]
    [NoetherianSpace T] (e : T ≃ₜ T) (C : Closeds T)
    (h : e '' (C : Set T) ⊆ (C : Set T)) :
    e '' (C : Set T) = (C : Set T) := by
  revert h
  induction C using (wellFounded_lt (α := Closeds T)).induction with
  | h C ih =>
    intro h
    by_contra hn
    let D : Closeds T := ⟨e '' (C : Set T), e.isClosedMap _ C.isClosed⟩
    have hlt : D < C := lt_of_le_of_ne h (fun he ↦ hn (congrArg SetLike.coe he))
    have he := ih D hlt (Set.image_mono h)
    exact hn ((Set.image_injective.mpr e.injective) he)

section GroundField

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A closed point of a locally finite-type scheme over an algebraically
closed field, as a rational point in the slice category. -/
def closedPointOver (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (x : X.left) (hx : IsClosed ({x} : Set X.left)) :
    Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X :=
  Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx)

@[simp]
theorem closedPointOver_apply (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (x : X.left) (hx : IsClosed ({x} : Set X.left)) :
    (closedPointOver X x hx).left (IsLocalRing.closedPoint k) = x :=
  pointOfClosedPoint_apply _ _ _ _

/-- A closed range condition for morphisms from a locally finite-type
scheme over an algebraically closed field can be checked on rational points. -/
theorem range_subset_of_rational_points {T Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType T.hom] (f : T ⟶ Y) (C : Set Y.left) (hC : IsClosed C)
    (h : ∀ a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T,
      (a ≫ f).left (IsLocalRing.closedPoint k) ∈ C) :
    Set.range f.left ⊆ C := by
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  have hh : closedPoints T.left ⊆ f.left ⁻¹' C := by
    intro x hx
    have he := h (closedPointOver T x hx)
    rwa [Over.comp_left, Scheme.Hom.comp_apply, closedPointOver_apply] at he
  have hc := closure_minimal hh (hC.preimage f.left.continuous)
  rw [closure_closedPoints] at hc
  rintro _ ⟨x, rfl⟩
  exact hc (Set.mem_univ x)

variable (G : GroupScheme (Spec (CommRingCat.of k)))

private abbrev rationalMonoidPoints := Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X

omit [IsAlgClosed k] in
private theorem rationalMonoidClosure_mul (M : Submonoid (rationalMonoidPoints G))
    {a b : rationalMonoidPoints G}
    (ha : a ∈ rationalPointClosure G (M : Set _))
    (hb : b ∈ rationalPointClosure G (M : Set _)) :
    a * b ∈ rationalPointClosure G (M : Set _) :=
  mem_rationalPointClosure_of_binary (· * ·) exists_comp_eq_mul_left exists_comp_eq_mul_right
    (fun _ hs _ ht ↦ subset_rationalPointClosure (H := G) (M : Set _) (M.mul_mem hs ht)) ha hb

set_option maxHeartbeats 1600000 in
omit [IsAlgClosed k] in
private theorem rationalMonoidClosure_inv [NoetherianSpace G.X.left]
    (M : Submonoid (rationalMonoidPoints G)) {a : rationalMonoidPoints G}
    (ha : a ∈ rationalPointClosure G (M : Set _)) :
    a⁻¹ ∈ rationalPointClosure G (M : Set _) := by
  let C : Closeds G.X.left := ⟨closure (rationalPointImage G (M : Set _)), isClosed_closure⟩
  let e := GrpObj.mulRight a
  have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  let ρ := e.hom.left.homeomorph
  let c := IsLocalRing.closedPoint k
  have he (b : rationalMonoidPoints G) : b ≫ e.hom = b * a := by
    change b ≫ ((𝟙 G.X) * (toUnit G.X ≫ a)) = b * a
    simp only [MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc]
    have hu : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) = 𝟙 _ := toUnit_unit
    rw [hu, Category.id_comp]
  have hC : ρ '' (C : Set G.X.left) ⊆ C := by
    apply Set.image_subset_iff.mpr
    apply closure_minimal _ (C.isClosed.preimage ρ.continuous)
    rintro _ ⟨b, hb, rfl⟩
    change e.hom.left (b.left c) ∈ (C : Set G.X.left)
    have hprod := rationalMonoidClosure_mul G M
      (subset_rationalPointClosure (H := G) (M : Set _) hb) ha
    change (b * a).left c ∈ (C : Set G.X.left) at hprod
    rwa [← he, Over.comp_left, Scheme.Hom.comp_apply] at hprod
  have hh := homeomorph_image_eq_of_subset ρ C hC
  have h₁ : (1 : rationalMonoidPoints G).left c ∈ (C : Set G.X.left) :=
    subset_rationalPointClosure (H := G) (M : Set _) M.one_mem
  obtain ⟨x, hx, hxe⟩ := hh.symm ▸ h₁
  have hia : ρ ((a⁻¹).left c) = (1 : rationalMonoidPoints G).left c :=
    congrArg (fun f : rationalMonoidPoints G ↦ f.left c)
      ((he a⁻¹).trans (inv_mul_cancel a))
  change (a⁻¹).left c ∈ (C : Set G.X.left)
  rw [ρ.injective (hia.trans hxe.symm)]
  exact hx

/-- The reduced closure of a submonoid of rational points in a finite-type
group over an algebraically closed field is a smooth closed subgroup. -/
def RationalMonoidClosureStatement
    {k : Type u} [Field k] [IsAlgClosed k] : Prop :=
  ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [LocallyOfFiniteType G.X.hom]
    [QuasiCompact G.X.hom] (M : Submonoid (rationalMonoidPoints G)),
    ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (j : H ⟶ G),
      IsClosedSubgroup j ∧ Smooth H.X.hom ∧
        Set.range j.hom.hom.left = closure (rationalPointImage G (M : Set _))

set_option maxHeartbeats 3000000 in
theorem exists_rationalMonoidClosure : RationalMonoidClosureStatement (k := k) := by
  intro G _ _ M
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsNoetherian G.X.left := {}
  let C : Closeds G.X.left := ⟨closure (rationalPointImage G (M : Set _)), isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let U := Over.mk (I.subschemeι ≫ G.X.hom)
  let j : U ⟶ G.X := Over.homMk I.subschemeι rfl
  have : IsReduced U.left := (Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker C).1
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : Mono j := Over.mono_of_mono_left _
  have hj : Set.range j.left = (C : Set G.X.left) := by
    change Set.range I.subschemeι = _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have : LocallyOfFiniteType U.hom :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ G.X.hom))
  have : LocallyOfFiniteType (U ⊗ U).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst U.hom U.hom ≫ U.hom))
  have : IsReduced (U ⊗ U).left := inferInstance
  have factor {T : Over (Spec (CommRingCat.of k))} [IsReduced T.left]
      (f : T ⟶ G.X) (h : Set.range f.left ⊆ (C : Set G.X.left)) :
      ∃ l : T ⟶ U, l ≫ j = f := by
    have hk : j.left.ker ≤ f.left.ker := by
      change I.subschemeι.ker ≤ f.left.ker
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact (Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker C).2 f.left h
    let l := IsClosedImmersion.lift j.left f.left hk
    have hl : l ≫ j.left = f.left := IsClosedImmersion.lift_fac _ _ _
    refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
    change l ≫ j.left ≫ G.X.hom = _
    rw [← Category.assoc, hl, Over.w]
  have hpoint (t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U) :
      t ≫ j ∈ rationalPointClosure G (M : Set _) := by
    change j.left (t.left (IsLocalRing.closedPoint k)) ∈ (C : Set G.X.left)
    rw [← hj]
    exact Set.mem_range_self _
  have h₁ : Set.range η[G.X].left ⊆ (C : Set G.X.left) := by
    rintro _ ⟨t, rfl⟩
    change PrimeSpectrum k at t
    rw [Subsingleton.elim t (IsLocalRing.closedPoint k)]
    exact subset_rationalPointClosure (H := G) (M : Set _) M.one_mem
  let m := (j ⊗ₘ j) ≫ μ[G.X]
  have hm : Set.range m.left ⊆ (C : Set G.X.left) := by
    apply range_subset_of_rational_points _ _ C.isClosed
    intro t
    have he : t ≫ m = ((t ≫ fst U U) ≫ j) * ((t ≫ snd U U) ≫ j) := by
      rw [Hom.mul_def]
      change t ≫ (j ⊗ₘ j) ≫ μ[G.X] = _
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    rw [he]
    exact rationalMonoidClosure_mul G M (hpoint (t ≫ fst U U)) (hpoint (t ≫ snd U U))
  let a := j ≫ ι[G.X]
  have ha : Set.range a.left ⊆ (C : Set G.X.left) := by
    apply range_subset_of_rational_points _ _ C.isClosed
    intro t
    have he : t ≫ a = (t ≫ j)⁻¹ := by
      change t ≫ j ≫ ι[G.X] = (t ≫ j)⁻¹
      rw [← Category.assoc, Hom.inv_def]
    rw [he]
    exact rationalMonoidClosure_inv G M (hpoint t)
  obtain ⟨i₀, hi₀⟩ := factor η[G.X] h₁
  obtain ⟨m₀, hm₀⟩ := factor m hm
  obtain ⟨a₀, ha₀⟩ := factor a ha
  let H : GroupScheme (Spec (CommRingCat.of k)) :=
    { X := U, grp := Langlands.CategoryTheory.GroupObjectDescent.grpObjOfMono j i₀ m₀ a₀ hi₀ hm₀ ha₀ }
  let f : H ⟶ G := Grp.homMk'' j hi₀ hm₀
  have : GrpObj (Over.mk U.hom) := H.grp
  have : Smooth U.hom := smooth_of_grpObj_of_isReduced U.hom
  exact ⟨H, f, inferInstanceAs (IsClosedImmersion j.left), ‹Smooth U.hom›, hj⟩

end GroundField

end Langlands.GroupScheme
