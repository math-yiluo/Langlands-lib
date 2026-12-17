import Langlands.GroupScheme.SectionOrbitGerbe
import Langlands.GroupScheme.SectionOrbitFramesProof
import Langlands.GroupScheme.OrbitGerbeReduction

/-! # The essential image of induction over an invariant parameter -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ActionStabilizer

open FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R T : Over S} [ModObj G.X R]
  (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (i : R ⟶ Z) (s : C ⟶ R)
  (c : T ⟶ C) (A : QuotientObject.Fiber G R T)
  (hi : ∀ {V : Over S} (g : V ⟶ G.X) (r : V ⟶ R), (g • r) ≫ i = b.act g (r ≫ i))
  (hs : s ≫ i = ε)

private theorem point_precomp {V W : Over T.left} (x : V ⟶ W)
    (a : W ⟶ (Over.pullback T.hom).obj R) :
    point T.hom R V (x ≫ a) = (Over.map T.hom).map x ≫ point T.hom R W a :=
  (Over.mapPullbackAdj T.hom).homEquiv_naturality_left_symm _ _

include hs in
theorem point_orbitPoint (V : Over T.left) :
    point T.hom R V (toUnit V ≫ orbitPoint s c) ≫ i = basePoint V ≫ c ≫ ε := by
  rw [point_precomp, orbitPoint, Equiv.apply_symm_apply, Category.assoc, Category.assoc,
    Category.assoc, hs, ← Category.assoc, map_basePoint]

include hi in
private theorem quotient_action {V : Over T.left}
    (g : V ⟶ ((baseChange T.hom).obj G).X) (x : V ⟶ A.P.X) :
    (Over.map T.hom).map (g • x) ≫ point T.hom R A.P.X A.a.hom ≫ i =
      b.act (baseChangePointsEquiv T.hom G V g)
        ((Over.map T.hom).map x ≫ point T.hom R A.P.X A.a.hom ≫ i) := by
  rw [← Category.assoc, ← point_precomp, A.a.equivariant, point_smul T.hom G R, hi,
    point_precomp, Category.assoc]
  rfl

include hi hs in
theorem isOrbitStabilizer_section [Mono i] [IsSeparated Z.hom] :
    IsOrbitStabilizer (sectionGroupInclusion b ε c) (orbitPoint s c) := by
  let e := Descent.pullbackComparison ε.left c.left (c ≫ ε).left rfl (stabilizerGroup b)
  have := (isClosedSubgroup_fibreInclusion b (c ≫ ε)).mono_overHom
  constructor
  · rw [sectionGroupInclusion, Grp.comp_hom_hom]
    infer_instance
  intro V g
  rw [← (point T.hom R V).injective.eq_iff, point_smul T.hom G R, ← cancel_mono i,
    hi, point_orbitPoint ε i s c hs]
  change b.act (baseChangePointsEquiv T.hom G V g) _ = _ ↔ _
  rw [← mem_range_fibreInclusion_iff b (c ≫ ε), SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v ≫ e.inv.hom.hom, ?_⟩
    change _ ≫ (e.hom ≫ fibreInclusion b (c ≫ ε)).hom.hom = _
    rw [Grp.comp_hom_hom, ← Category.assoc, Category.assoc v, ← Grp.comp_hom_hom,
      e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  · rintro ⟨j, rfl⟩
    refine ⟨j ≫ e.hom.hom.hom, ?_⟩
    rw [sectionGroupInclusion, Grp.comp_hom_hom, Category.assoc]

include hi hs in
theorem hasLocalFrame_iff_overParameter [Mono i] [IsSeparated Z.hom]
    (p : G.X ⊗ C ⟶ R) [Smooth p.left] [Surjective p.left]
    (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (hp : p ≫ i = sectionOrbit b ε) :
    HasLocalFrame (orbitPoint s c) A ↔ OverParameter χ i c A := by
  constructor
  · rintro ⟨U, hfl, hlfp, hsur, x, hx⟩
    let W := U ⊗ A.P.X
    let u : W ⟶ U := fst U A.P.X
    let z : W ⟶ A.P.X := snd U A.P.X
    have : EffectiveEpi ((Over.map T.hom).map z).left := by
      change EffectiveEpi (pullback.snd U.hom A.P.X.hom)
      infer_instance
    obtain ⟨g, hg, _⟩ := A.P.simplyTransitive (u ≫ x) z
    have hx' : (u ≫ x) ≫ A.a.hom = toUnit W ≫ orbitPoint s c := by
      rw [Category.assoc, hx, ← Category.assoc, comp_toUnit]
    unfold OverParameter
    apply CocycleTorsor.hom_ext_of_effectiveEpi ((Over.map T.hom).map z)
    rw [← Category.assoc _ (basePoint A.P.X), map_basePoint, ← hg,
      ← Category.assoc (point T.hom R A.P.X A.a.hom), ← Category.assoc,
      quotient_action b i A hi, ← Category.assoc _ (point T.hom R A.P.X A.a.hom),
      ← point_precomp, hx', point_orbitPoint ε i s c hs, SchemeAction.act, Category.assoc,
      hχ, lift_snd_assoc, Category.assoc, Category.assoc, hε, Category.comp_id]
  · intro he
    have ho : IsOrbitObject b χ i c A.P (point T.hom R A.P.X A.a.hom) :=
      ⟨he, quotient_action b i A hi⟩
    obtain ⟨U, hf, hl, hu, x, hx⟩ := exists_sectionFrame b χ ε i c A.P _ p hχ hε hp ho
    refine ⟨U, hf, hl, hu, x, (point T.hom R U).injective ((cancel_mono i).mp ?_)⟩
    rw [point_precomp, Category.assoc, point_orbitPoint ε i s c hs]
    exact hx

theorem sectionOrbitGerbe_of_orbitGerbe (gerbe : OrbitGerbeStatement.{u}) :
    SectionOrbitGerbeStatement.{u} := by
  intro S G _ _ Z C R _ _ b χ ε i _ _ s p _ _ hi hχ hε hs hp T c
  have hsm : Smooth (sectionOrbit b ε).left := by
    rw [← hp, Over.comp_left]
    infer_instance
  have : Smooth (fibreGroup b ε).X.hom := smooth_sectionStabilizer b χ ε hχ hε hsm
  have : IsClosedImmersion (fibreInclusion b ε).hom.hom.left :=
    isClosedSubgroup_fibreInclusion b ε
  have : IsAffineHom ((baseChange C.hom).obj G).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom C.hom) inferInstance
  have : IsAffineHom (fibreGroup b ε).X.hom := by
    rw [← (fibreInclusion b ε).hom.hom.w]
    infer_instance
  have : IsAffineHom ((baseChange c.left).obj (fibreGroup b ε)).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (fibreGroup b ε).X.hom c.left) inferInstance
  have : IsAffineHom ((baseChange T.hom).obj G).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom T.hom) inferInstance
  have : Smooth ((baseChange c.left).obj (fibreGroup b ε)).X.hom :=
    inferInstanceAs (Smooth (pullback.snd (fibreGroup b ε).X.hom c.left))
  have : Smooth ((baseChange T.hom).obj G).X.hom :=
    inferInstanceAs (Smooth (pullback.snd G.X.hom T.hom))
  obtain ⟨F, hF⟩ := gerbe _ _ (isOrbitStabilizer_section b ε i s c hi hs)
  exact ⟨F, hF, fun A => (hF.2.2.1 A).trans
    (hasLocalFrame_iff_overParameter b χ ε i s c A hi hs p hχ hε hp)⟩

theorem sectionOrbitGerbe_of_twist (twist : TwistedTorsorStatement.{u}) :
    SectionOrbitGerbeStatement.{u} :=
  sectionOrbitGerbe_of_orbitGerbe (orbitGerbe_of_twist twist)

theorem sectionOrbitGerbe : SectionOrbitGerbeStatement.{u} :=
  sectionOrbitGerbe_of_twist FppfTorsor.twistedTorsorStatement

end Langlands.GroupScheme.ActionStabilizer
