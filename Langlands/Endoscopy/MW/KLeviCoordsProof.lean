import Langlands.Endoscopy.MW.KLeviCoords
import Langlands.Endoscopy.MW.KLeviProof

/-! # Restricting the corrected comparison to the Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

namespace KLeviSpace
variable {K : KSpace} (L : KLeviSpace K) (i j : L.support)

private theorem chart : IsSpaceChart (K.θ i.val) (L.part i).origin.actM (L.part i).m
    (L.part i).origin.z ((L.part i).leviPoints (K.θ i.val)) :=
  ((parabolicSpaces (L.part i).toParabolicPair (K.θ i.val)).2.2.1 (L.part i).origin).2

theorem incl_injective {T : RealTest} : Function.Injective (L.incl i (T := T)) := by
  intro x y h
  have := (L.part i).toParabolicPair.mono_m
  apply (cancel_mono (L.part i).m.hom.hom).mp
  exact mul_right_cancel h

theorem incl_mem {T : RealTest} (x : T ⟶ (L.part i).M.X) :
    L.incl i x ∈ (L.part i).leviPoints (K.θ i.val) T :=
  ((L.chart i).1 T _).mpr ⟨x, rfl, fun _ h => L.incl_injective i h⟩

theorem embedAt_eq (p : rationalPoints (L.part i).M) : L.embedAt i p = L.incl i p := by
  rw [embedAt, incl, translateInclusion, constantPoint_self]
  rfl

theorem embed_injective : Function.Injective L.embed := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have e : i = j := Subtype.ext (congrArg Sigma.fst h)
  subst j
  have hxy : L.embedAt i x = L.embedAt i y := eq_of_heq (Sigma.mk.inj h).2
  rw [embedAt_eq, embedAt_eq] at hxy
  exact congrArg (Sigma.mk i) (L.incl_injective i hxy)

theorem contains_iff (p : K.points) : L.Contains p ↔ p ∈ Set.range L.embed := by
  constructor
  · rintro ⟨h, hp⟩
    obtain ⟨x, hx, _⟩ := ((L.chart ⟨p.1, h⟩).1 _ _).mp hp
    refine ⟨⟨⟨p.1, h⟩, x⟩, ?_⟩
    exact congrArg (Sigma.mk p.1) ((L.embedAt_eq _ _).trans hx)
  · rintro ⟨⟨i, x⟩, rfl⟩
    refine ⟨i.property, ?_⟩
    change L.embedAt i x ∈ (L.part i).leviPoints (K.θ i.val) _
    rw [embedAt_eq]
    exact L.incl_mem i x

theorem embedAt_conj (x g : rationalPoints (L.part i).M) :
    L.embedAt i ((rationalTwist (L.part i).origin.actM).conj g x) =
      (rationalTwist (K.θ i.val)).conj (rationalPoints.map (L.part i).m g) (L.embedAt i x) := by
  rw [embedAt_eq, embedAt_eq]
  have h := (L.chart i).2.2 (Over.mk (𝟙 _)) g⁻¹ x g
  rw [GrpObj.inv_comp] at h
  exact h

section Restriction
variable (g : K.GeomPoints i.val)
  (hg : K.Matches i.val j.val (L.part i).toParabolicPair (L.part j).toParabolicPair g)

include hg in
private theorem restrict_group :
    ∃ e : LocalGroupIso (L.part j).M (L.part i).M (barSpec ℝ),
      ∀ {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (L.part j).M.X),
      e.toFun a x ≫ (L.part i).m.hom.hom = K.adjusted i.val j.val g a (x ≫ (L.part j).m.hom.hom) := by
  have := (L.part i).toParabolicPair.mono_m
  have := (L.part j).toParabolicPair.mono_m
  have aux : ∀ (T : RealTest) (a : T ⟶ barSpec ℝ) (x : T ⟶ (L.part j).M.X),
      ∃ y : T ⟶ (L.part i).M.X, y ≫ (L.part i).m.hom.hom =
        K.adjusted i.val j.val g a (x ≫ (L.part j).m.hom.hom) := by
    intro T a x
    exact SubgroupFunctor.mem_range.mp ((hg T a _).2.mpr (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩))
  choose E hE using aux
  let f (T : RealTest) (a : T ⟶ barSpec ℝ) : (T ⟶ (L.part j).M.X) →* (T ⟶ (L.part i).M.X) :=
    { toFun := E T a
      map_one' := by
        apply (cancel_mono (L.part i).m.hom.hom).mp
        rw [hE, MonObj.one_comp, MonObj.one_comp, map_one]
      map_mul' := by
        intro x y
        apply (cancel_mono (L.part i).m.hom.hom).mp
        rw [hE, MonObj.mul_comp, MonObj.mul_comp, hE, hE, map_mul] }
  have bij : ∀ (T : RealTest) (a : T ⟶ barSpec ℝ), Function.Bijective (f T a) := by
    intro T a
    change Function.Bijective (E T a)
    constructor
    · intro x y h
      apply (cancel_mono (L.part j).m.hom.hom).mp
      apply (K.adjusted i.val j.val g a).injective
      rw [← hE, ← hE, h]
    · intro y
      obtain ⟨u, hu⟩ := (K.adjusted i.val j.val g a).surjective (y ≫ (L.part i).m.hom.hom)
      have mem := (hg T a u).2.mp (by rw [hu]; exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
      obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp mem
      refine ⟨x, (cancel_mono (L.part i).m.hom.hom).mp ?_⟩
      rw [hE, hx, hu]
  refine ⟨⟨fun {T} a => MulEquiv.ofBijective (f T a) (bij T a), ?_⟩, fun {_} a x => hE _ a x⟩
  intro T U b a x
  change E U (b ≫ a) (b ≫ x) = b ≫ E T a x
  apply (cancel_mono (L.part i).m.hom.hom).mp
  rw [hE, Category.assoc, Category.assoc, hE, KSpace.adjusted_apply, KSpace.adjusted_apply,
    LocalGroupIso.naturality, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]

private theorem incl_left {T : RealTest} (x y : T ⟶ (L.part i).M.X) :
    L.incl i (x * y) = (x ≫ (L.part i).m.hom.hom) * L.incl i y := by
  rw [incl, incl, translateInclusion, translateInclusion, MonObj.mul_comp, mul_assoc]

private theorem incl_right {T : RealTest} (x y : T ⟶ (L.part i).M.X) :
    L.incl i (x * (y ≫ (L.part i).origin.actM.hom.hom.hom)) =
      L.incl i x * ((y ≫ (L.part i).m.hom.hom) ≫ (K.θ i.val).hom.hom.hom) := by
  have h := (L.chart i).2.2 T 1 x y
  rw [one_mul, MonObj.one_comp, one_mul] at h
  exact h

private theorem adjusted_left {T : RealTest} (a : T ⟶ barSpec ℝ)
    (x y : T ⟶ (K.family.component j.val).G.X) :
    K.adjustedSpace i.val j.val g a (x * y) =
      K.adjusted i.val j.val g a x * K.adjustedSpace i.val j.val g a y := by
  simp only [KSpace.adjustedSpace, SpaceMaps.transport_apply, KSpace.adjusted_apply, map_mul]
  group

private theorem adjusted_right {T : RealTest} (a : T ⟶ barSpec ℝ)
    (x y : T ⟶ (K.family.component j.val).G.X) :
    K.adjustedSpace i.val j.val g a (x * (y ≫ (K.θ j.val).hom.hom.hom)) =
      K.adjustedSpace i.val j.val g a x * (K.adjusted i.val j.val g a y ≫ (K.θ i.val).hom.hom.hom) := by
  simp only [KSpace.adjustedSpace, SpaceMaps.transport_apply, KSpace.adjusted_apply, map_mul,
    MonObj.mul_comp, GrpObj.inv_comp]
  rw [eq_mul_inv_iff_mul_eq.mpr (K.maps.intertwine i.val j.val a y)]
  group

include hg in
theorem restriction : ∃ e s, L.Restricts i j g e s := by
  obtain ⟨e, he⟩ := L.restrict_group i j g hg
  have mem := (K.matches_spaces _ _ _ _ _ hg (barSpec ℝ) (𝟙 _) (L.incl j 1)).2.mpr (L.incl_mem j 1)
  obtain ⟨s, hs, _⟩ := ((L.chart i).1 _ _).mp mem
  change L.incl i s = _ at hs
  have zero : ∀ {T : RealTest} (a : T ⟶ barSpec ℝ), L.incl i (a ≫ s) =
      K.adjustedSpace i.val j.val g a (L.incl j 1) := by
    intro T a
    have h := congrArg (fun y => a ≫ y) hs
    rw [KSpace.adjustedSpace_pull, Category.comp_id] at h
    have hi : L.incl i (a ≫ s) = a ≫ L.incl i s := (L.chart i).2.1 a s
    have hj : L.incl j (a ≫ (1 : barSpec ℝ ⟶ (L.part j).M.X)) = a ≫ L.incl j 1 :=
      (L.chart j).2.1 a 1
    rw [hi, h, ← hj, MonObj.comp_one]
  have hspace : ∀ {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (L.part j).M.X),
      L.incl i (e.toFun a x * (a ≫ s)) = K.adjustedSpace i.val j.val g a (L.incl j x) := by
    intro T a x
    rw [incl_left, he, zero, ← adjusted_left, ← incl_left, mul_one]
  refine ⟨e, s, ?_⟩
  intro T a x
  refine ⟨he a x, hspace a x, L.incl_injective i ?_⟩
  rw [hspace, incl_right, he, zero, ← adjusted_right, ← incl_right, one_mul]

theorem restrict_unique {e f : LocalGroupIso (L.part j).M (L.part i).M (barSpec ℝ)}
    {s t : barSpec ℝ ⟶ (L.part i).M.X} (he : L.Restricts i j g e s) (hf : L.Restricts i j g f t) :
    f = e ∧ t = s := by
  have := (L.part i).toParabolicPair.mono_m
  constructor
  · have h : @f.toFun = @e.toFun := by
      funext T a
      apply MulEquiv.ext
      intro x
      exact (cancel_mono (L.part i).m.hom.hom).mp (((hf T a x).1).trans (he T a x).1.symm)
    cases e
    cases f
    cases h
    rfl
  · have h := L.incl_injective i (((hf _ (𝟙 _) 1).2.1).trans (he _ (𝟙 _) 1).2.1.symm)
    simpa only [map_one, one_mul, Category.id_comp] using h

end Restriction
end KLeviSpace

theorem kLeviCoords : KLeviCoordsStatement := by
  intro K L
  refine ⟨L.embed_injective, L.contains_iff, fun i x => ⟨L.embedAt_eq i x, L.embedAt_conj i x⟩, ?_⟩
  intro i j g hg
  obtain ⟨e, s, h⟩ := L.restriction i j g hg
  exact ⟨e, s, h, fun _ _ => L.restrict_unique i j g h⟩

end Langlands.Endoscopy.MW
