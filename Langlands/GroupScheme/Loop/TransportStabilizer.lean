import Langlands.GroupScheme.Loop.CameralAdicTransport
import Langlands.GroupScheme.Loop.StabilizerConjugacy

/-! # Stabilizers of transported section vectors -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u

namespace Langlands.GroupScheme.Loop.LieTransport

open Langlands.GroupScheme.Lie SectionTangent ActionStabilizer FppfTorsor
open FppfTorsor.TwistBaseChange

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C T U : Over S}
    [b : ModObj G.X Z] {ε : C ⟶ Z} {L : LieChart G Z} {c d : T ⟶ C}
    (t : LieTransport (G := G) b ε L c d)

/-- The vector obtained by conjugating the first section. -/
def translate : T ⟶ Z := t.conjugator • (c ≫ ε)

private theorem commutes [IsCommMonObj (fibreGroup b ε).X]
    (a : U ⟶ C) (g h : U ⟶ G.X) (hg : g • (a ≫ ε) = a ≫ ε) (hh : h • (a ≫ ε) = a ≫ ε) :
    g * h = h * g := by
  obtain ⟨x, rfl⟩ := (exists_ambient_iff ε a _).mpr hg
  obtain ⟨y, rfl⟩ := (exists_ambient_iff ε a _).mpr hh
  rw [← map_mul, ← map_mul, mul_comm]

private theorem tangent_fixes (i : U ⟶ T) :
    (L.points U (i ≫ t.translate)).val • (infinitesimalProj U ≫ i ≫ d ≫ ε) =
      infinitesimalProj U ≫ i ≫ d ≫ ε := by
  have h := (exists_ambient_iff (b := b) ε (infinitesimalProj T ≫ d) _).mp
    ⟨t.tangent.val, rfl⟩
  change (differential ε d t.tangent).val • ((infinitesimalProj T ≫ d) ≫ ε) = _ at h
  rw [t.image, Category.assoc] at h
  have he := congrArg (fun z => infinitesimalMap i ≫ z) h
  rw [ModObj.comp_smul, infinitesimalMap_proj_assoc] at he
  rw [L.naturality]
  exact he

variable [IsCommMonObj (fibreGroup b ε).X]

private theorem fixes_translate (i : U ⟶ T) (g : U ⟶ G.X)
    (h : g • (i ≫ d ≫ ε) = i ≫ d ≫ ε) :
    g • (i ≫ t.translate) = i ≫ t.translate := by
  apply (L.points U).injective
  apply Subtype.ext
  rw [L.adjoint, mul_inv_eq_iff_eq_mul]
  apply commutes (ε := ε) (infinitesimalProj U ≫ i ≫ d)
  · rw [Category.assoc, Category.assoc, ← ModObj.comp_smul, h]
  · rw [Category.assoc, Category.assoc]
    exact t.tangent_fixes i

private theorem translate_commutes (i : U ⟶ T) (g h : U ⟶ G.X)
    (hg : g • (i ≫ t.translate) = i ≫ t.translate)
    (hh : h • (i ≫ t.translate) = i ≫ t.translate) : g * h = h * g := by
  let r := i ≫ t.conjugator
  have hx (a : U ⟶ G.X) (ha : a • (i ≫ t.translate) = i ≫ t.translate) :
      (r⁻¹ * a * r) • ((i ≫ c) ≫ ε) = (i ≫ c) ≫ ε := by
    rw [translate, ModObj.comp_smul, ← Category.assoc i c] at ha
    rw [mul_smul, mul_smul, ha, inv_smul_smul]
  have he := commutes _ _ _ (hx g hg) (hx h hh)
  simp only [mul_assoc, mul_inv_cancel_left, mul_left_cancel_iff] at he
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel he

/-- Equality of the two stabilizers holds after every change of test. -/
theorem stabilizer_iff (hL : L.SelfCentralizing) (i : U ⟶ T) (g : U ⟶ G.X) :
    g • (i ≫ t.translate) = i ≫ t.translate ↔ g • (i ≫ d ≫ ε) = i ≫ d ≫ ε := by
  refine ⟨fun hg => ?_, t.fixes_translate i g⟩
  apply (L.points U).injective
  apply Subtype.ext
  rw [L.adjoint, mul_inv_eq_iff_eq_mul]
  apply t.translate_commutes (infinitesimalProj U ≫ i)
  · rw [Category.assoc, ← ModObj.comp_smul, hg]
  · apply t.fixes_translate
    rw [Category.assoc]
    exact hL _

variable {R : Scheme.{u}} {r : R ⟶ S} (i : Over.mk r ⟶ T)

/-- A point over `r`, regarded as a section on the new base. -/
def sectionOver {V : Over S} (x : Over.mk r ⟶ V) : 𝟙_ _ ⟶ (Over.pullback r).obj V :=
  (point r V (𝟙_ _)).symm (ActionStabilizer.basePoint (Z := Over.mk r) _ ≫ x)

theorem point_sectionOver {V : Over S} (x : Over.mk r ⟶ V) (W : Over R) :
    point r V W (toUnit W ≫ sectionOver x) = ActionStabilizer.basePoint (Z := Over.mk r) W ≫ x := by
  rw [sectionOver, (Over.mapPullbackAdj r).homEquiv_naturality_left_symm,
    Equiv.apply_symm_apply, ← Category.assoc]
  exact congrArg (· ≫ x) (ActionStabilizer.map_basePoint (Z := Over.mk r) (toUnit W))

local instance : ModObj ((baseChange r).obj G).X ((Over.pullback r).obj Z) :=
  action r G Z

/-- The transported vector has the second section's stabilizer over the new base. -/
theorem stabilizer_over (hL : L.SelfCentralizing)
    {H : GroupScheme R} {φ : H ⟶ (baseChange r).obj G}
    (hd : IsOrbitStabilizer φ (sectionOver ((i ≫ d) ≫ ε))) :
    IsOrbitStabilizer φ (sectionOver (i ≫ t.translate)) := by
  refine ⟨hd.1, ?_⟩
  intro W g
  rw [← hd.2 g, ← (point r Z W).injective.eq_iff, ← (point r Z W).injective.eq_iff
    (a := g • (toUnit W ≫ sectionOver ((i ≫ d) ≫ ε)))]
  rw [point_smul, point_smul, point_sectionOver, point_sectionOver, Category.assoc i]
  simpa only [Category.assoc] using t.stabilizer_iff hL
    (ActionStabilizer.basePoint (Z := Over.mk r) W ≫ i) (point r G.X W g)

/-- For any representing subgroups after base change, the given conjugator
induces an isomorphism compatible with the two inclusions. -/
theorem conjugates_over (hL : L.SelfCentralizing)
    {J H : GroupScheme R} {θ : J ⟶ (baseChange r).obj G} {φ : H ⟶ (baseChange r).obj G}
    (hc : IsOrbitStabilizer θ (sectionOver ((i ≫ c) ≫ ε)))
    (hd : IsOrbitStabilizer φ (sectionOver ((i ≫ d) ≫ ε))) :
    ∃ e : J ≅ H, Conjugates θ φ e (sectionOver (i ≫ t.conjugator)) := by
  let g : 𝟙_ _ ⟶ ((baseChange r).obj G).X := sectionOver (i ≫ t.conjugator)
  have he : g •
      sectionOver ((i ≫ c) ≫ ε) = sectionOver (i ≫ t.translate) := by
    apply (point r Z _).injective
    unfold g
    rw [point_smul, sectionOver, sectionOver, sectionOver, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, translate, ModObj.comp_smul,
      ModObj.comp_smul, Category.assoc i]
  exact ⟨_, Conjugates.stabilizerIso_spec hc (t.stabilizer_over i hL hd) he⟩

end Langlands.GroupScheme.Loop.LieTransport
