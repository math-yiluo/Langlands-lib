import Langlands.Ngo.Hitchin.RigidifiedSpace
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceLimitModelExistenceProof

/-! # Detecting the diagonal using the identity fibre of an atlas -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.AlgebraicSpace.GroupIdentity

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {k : Type u} [Field k]
local notation "B" => Spec (CommRingCat.of k)

/-- A smooth chart mapping étale-surjectively to a group presheaf, with
quasi-compact inclusion of the fibre over the identity into the chart. -/
structure IdentityFibreAtlas (G : (Over B)ᵒᵖ ⥤ AddCommGrpCat.{u+1}) where
  chart : Over B
  smooth : Smooth chart.hom
  map : (schemeYoneda B).obj chart ⟶ underlying G
  etale : IsEtale map
  surjective : IsSurjective map
  fibre : Over B
  inclusion : fibre ⟶ chart
  square : IsPullback ((schemeYoneda B).map inclusion)
    ((schemeYoneda B).map (Over.mkIdTerminal.from fibre)) map (GroupIdentity.zero G)
  qc : QuasiCompact inclusion.left

namespace IdentityFibreAtlas

private lemma closed_of_mono {Z U : Scheme.{u}} (i : Z ⟶ U) (p : U ⟶ B)
    [Mono i] [QuasiCompact i] [Etale (i ≫ p)] : AlgebraicGeometry.IsClosedImmersion i := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @AlgebraicGeometry.IsClosedImmersion)
    U.affineCover
  intro j
  let i' := pullback.snd i (U.affineCover.f j)
  let p' := U.affineCover.f j ≫ p
  have w : i' ≫ p' = pullback.fst i (U.affineCover.f j) ≫ (i ≫ p) := by
    dsimp [i', p']
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
  have : Etale (i' ≫ p') := by rw [w]; infer_instance
  have : LocallyQuasiFinite (i' ≫ p') :=
    Langlands.AlgebraicGeometry.GenericFiniteness.locallyQuasiFinite_of_formallyUnramified _
  have : QuasiCompact p' := by unfold p'; infer_instance
  have : IsFinite (i' ≫ p') := IsFinite.of_locallyQuasiFinite (i' ≫ p')
  have : IsFinite i' := IsFinite.of_comp i' p'
  exact (IsClosedImmersion.iff_isFinite_and_mono i').mpr ⟨inferInstance, inferInstance⟩

variable {G : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ AddCommGrpCat.{u+1}}
  (A : IdentityFibreAtlas G)

/-- The identity fibre is closed in the chart, even for charts with
infinitely many components. -/
theorem closed : AlgebraicGeometry.IsClosedImmersion A.inclusion.left := by
  have hz : Mono (GroupIdentity.zero G) := by
    constructor
    intro T a b _
    ext t x
    apply ULift.ext
    exact Over.mkIdTerminal.hom_ext _ _
  have hi : Mono A.inclusion := (schemeYoneda B).mono_of_mono_map (A.square.mono_fst_of_mono hz)
  have := A.qc
  have hp : Etale (Over.mkIdTerminal.from A.fibre).left :=
    A.etale.projection _ _ _ A.square
  have ht : (Over.mkIdTerminal.from A.fibre).left = A.fibre.hom := by simp
  have : Etale (A.inclusion.left ≫ A.chart.hom) := by
    rw [Over.w, ← ht]
    exact hp
  exact closed_of_mono A.inclusion.left A.chart.hom

/-- A point of the chart maps to the identity precisely when it factors
through the specified fibre. -/
theorem factors {T : Over B} (v : T ⟶ A.chart) :
    (∃ l : T ⟶ A.fibre, l ≫ A.inclusion = v) ↔
      A.map.app (op T) (ULift.up v) = (0 : G.obj (op T)) := by
  let Y := schemeYoneda B
  let t := Over.mkIdTerminal.from T
  have w : Y.map v ≫ A.map = Y.map t ≫ GroupIdentity.zero G ↔
      A.map.app (op T) (ULift.up v) = (0 : G.obj (op T)) := by
    rw [← (uliftYonedaEquiv (F := underlying G) (X := T)).injective.eq_iff]
    simp only [uliftYonedaEquiv_comp, Y, schemeYoneda]
    simp [uliftYonedaEquiv, GroupIdentity.zero]
  rw [← w]
  constructor
  · rintro ⟨l, rfl⟩
    rw [Functor.map_comp, Category.assoc, A.square.w, ← Category.assoc, ← Functor.map_comp]
    exact congrArg (fun z => Y.map z ≫ GroupIdentity.zero G) (Over.mkIdTerminal.hom_ext _ _)
  · intro h
    obtain ⟨l, hl⟩ := Y.map_surjective (A.square.lift (Y.map v) (Y.map t) h)
    exact ⟨l, Y.map_injective (by rw [Functor.map_comp, hl]; exact A.square.lift_fst _ _ _)⟩

include A in
private theorem lift {T : Over B} (z : G.obj (op T)) :
    ∃ (V : Over B) (p : V ⟶ T) (v : V ⟶ A.chart), Etale p.left ∧ Surjective p.left ∧
      A.map.app (op V) (ULift.up v) = G.map p.op z := by
  let g : (schemeYoneda B).obj T ⟶ underlying G := uliftYonedaEquiv.symm z
  let p := A.etale.rep.snd g
  have h := A.etale.rep.isPullback g
  have hpe : Etale p.left := A.etale.projection _ _ _ h
  have hps : Surjective p.left := A.surjective.projection _ _ _ h
  obtain ⟨v, hv⟩ := (schemeYoneda B).map_surjective (A.etale.rep.fst g)
  refine ⟨_, p, v, hpe, hps, ?_⟩
  have u := congrArg (fun d : (schemeYoneda B).obj (A.etale.rep.pullback g) ⟶ underlying G =>
    d.app (op (A.etale.rep.pullback g)) ⟨𝟙 _⟩) h.w
  change _ = g.app (op (A.etale.rep.pullback g)) ⟨p⟩
  simpa [← hv, p] using u

include A in
/-- Closedness descends along the atlas applied to the difference of two sections. -/
theorem closed_diagonal
    (hF : CategoryTheory.Presheaf.IsSheaf (Scheme.fppfTopology.over B) (underlying G)) :
    Langlands.AlgebraicGeometry.AlgebraicSpace.IsClosedImmersion (diag (underlying G)) := by
  apply isClosedImmersion_diag_of_representsEqualizer
  intro T x y
  obtain ⟨W, p, v, he, hs, hv⟩ := A.lift ((show G.obj (op T) from x) - y)
  refine SpaceLimitModels.exists_closed_representsEqualizer_of_fppf_local hF x y
    (Sieve.generate (Presieve.singleton p)) (SpaceFilteredPoints.generate_singleton_mem_fppfTopology p) ?_
  rintro V g ⟨W', r, s, hs', rfl⟩
  cases hs'
  let m := r ≫ v
  let Z := pullback m A.inclusion
  let i : Z ⟶ V := pullback.fst m A.inclusion
  have hi : AlgebraicGeometry.IsClosedImmersion i.left := by
    exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion)
      ((IsPullback.of_hasPullback m A.inclusion).map (Over.forget B)).flip A.closed
  refine ⟨Z, i, hi, fun L j => ?_⟩
  have u : (∃ z : L ⟶ Z, z ≫ i = j) ↔ ∃ l : L ⟶ A.fibre, l ≫ A.inclusion = (j ≫ r) ≫ v := by
    rw [Category.assoc]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z ≫ pullback.snd m A.inclusion, by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]⟩
    · rintro ⟨l, hl⟩
      exact ⟨pullback.lift j l hl.symm, pullback.lift_fst _ _ _⟩
  rw [u, A.factors, schemeYoneda_app_up, op_comp, Functor.map_comp, types_comp_apply,
    ← schemeYoneda_app_up, hv]
  change G.map (j ≫ r).op (G.map p.op ((show G.obj (op T) from x) - y)) = 0 ↔
    G.map j.op (G.map (r ≫ p).op x) = G.map j.op (G.map (r ≫ p).op y)
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, map_sub, sub_eq_zero]

/-- The usual presentation with immersed diagonal, transported to a sheaf
identified with the underlying presheaf of the group. -/
def toSmoothEtaleAtlas {F : Langlands.AlgebraicGeometry.AlgebraicSpace.Presheaf B}
    (e : underlying G ≅ F)
    (hF : CategoryTheory.Presheaf.IsSheaf (Scheme.fppfTopology.over B) F) :
    SmoothEtaleAtlas F where
  immersion := by
    have hd := relative_diag_of_iso @AlgebraicGeometry.IsClosedImmersion e
      (A.closed_diagonal ((CategoryTheory.Presheaf.isSheaf_of_iso_iff e).mpr hF))
    refine MorphismProperty.relative_monotone ?_ _ hd
    intro X Y f hf
    have : AlgebraicGeometry.IsClosedImmersion f.left := hf
    exact inferInstanceAs (IsImmersion f.left)
  chart := A.chart
  smooth := A.smooth
  map := A.map ≫ e.hom
  etale := A.etale.comp_iso e
  surjective := A.surjective.comp_iso e

end IdentityFibreAtlas
end Langlands.Ngo.Hitchin
