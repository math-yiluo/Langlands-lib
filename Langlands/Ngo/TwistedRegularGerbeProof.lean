import Langlands.Ngo.TwistedRegularGerbe
import Langlands.Ngo.TwistedRegularOrbitProof
import Langlands.Ngo.Endoscopy.FormProof
import Langlands.GroupScheme.SectionGerbeCoherenceReduction
import Langlands.AlgebraicGeometry.SmoothEtaleSourceDescentProof

/-! # Neutralization of the twisted regular quotient -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.SchemeAction
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

section

variable {S : Scheme.{u}} {G : GroupScheme S} {C Z : Over S} {b : SchemeAction G Z}
  {ε : C ⟶ Z} {W : Z.left.Opens}

private theorem translate_mem {T : Over S} (g : T ⟶ G.X) (x : T ⟶ Z) (t : T.left)
    (ht : x.left t ∈ Set.range (sectionOrbit b ε).left) :
    (b.act g x).left t ∈ Set.range (sectionOrbit b ε).left := by
  let p := sectionOrbit b ε
  obtain ⟨w, hw⟩ := (Scheme.Pullback.range_snd p.left x.left).ge ht
  let R := Over.mk (pullback.snd p.left x.left ≫ T.hom)
  let i : R ⟶ T := Over.homMk (pullback.snd _ _) rfl
  let y : R ⟶ G.X ⊗ C := Over.homMk (pullback.fst p.left x.left) (by
    rw [← Over.w p, pullback.condition_assoc, Over.w x]; rfl)
  have he : i ≫ x = y ≫ p := by ext1; exact pullback.condition.symm
  have ht' : i ≫ b.act g x = lift ((i ≫ g) * (y ≫ fst _ _)) (y ≫ snd _ _) ≫ p := by
    rw [b.naturality, he]
    unfold p sectionOrbit
    rw [b.naturality, b.naturality, lift_fst, lift_snd_assoc, b.act_mul, Category.assoc]
  refine ⟨(lift ((i ≫ g) * (y ≫ fst _ _)) (y ≫ snd _ _)).left w, ?_⟩
  change (_ ≫ p : R ⟶ Z).left w = _
  rw [← ht', Over.comp_left, Scheme.Hom.comp_apply, show i.left w = t from hw]

theorem SmoothSectionOrbit.invariant (h : SmoothSectionOrbit b ε W) : b.IsInvariantOpen W := by
  apply SetLike.ext
  intro t
  let g := fst G.X Z
  let x := snd G.X Z
  have e : b.act g x = b.hom := by simp [act, g, x]
  change b.hom.left t ∈ (W : Set _) ↔ x.left t ∈ (W : Set _)
  rw [← h.range_eq, ← e]
  refine ⟨fun ht => ?_, translate_mem g x t⟩
  have hx := translate_mem g⁻¹ _ t ht
  rwa [← b.act_mul, inv_mul_cancel, b.act_one] at hx

theorem SmoothSectionOrbit.smooth_restriction [Smooth G.X.hom] {χ : Z ⟶ C}
    (h : SmoothSectionOrbit b ε W) (hb : b.hom ≫ χ = snd G.X Z ≫ χ) (he : ε ≫ χ = 𝟙 C) :
    Smooth (openSubschemeι W ≫ χ).left := by
  obtain ⟨ht, hs, hu⟩ := h
  let t := liftToOpen W (sectionOrbit b ε) ht
  have hcomp : t ≫ openSubschemeι W ≫ χ = snd G.X C := by
    rw [← Category.assoc, liftToOpen_comp, sectionOrbit_comp_of_invariant hb he]
  have : Smooth (t.left ≫ (openSubschemeι W ≫ χ).left) := by
    rw [← Over.comp_left, hcomp]
    exact inferInstanceAs (Smooth (pullback.snd G.X.hom C.hom))
  exact Langlands.AlgebraicGeometry.smooth_of_smooth_of_surjective_of_smooth_comp t.left _

end

theorem twistedRegularGerbe : TwistedRegularGerbeStatement.{u,v,w,z} := by
  intro k _ G _ p hc X _ I _ Y _ P e S f D _ ρ a A β B V W U χ ε K
  have hB := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
  have := hB.smooth
  have := hB.isAffineHom
  have := U.affine
  have : IsOpenImmersion (openSubschemeι K.regular).left :=
    inferInstanceAs (IsOpenImmersion K.regular.ι)
  have horb := (twistedRegularOrbit hc K).2.1
  have hU := horb.invariant
  have he := horb.range_section
  have hb : U.adjointAction.hom ≫ K.pair.characteristic = snd B.bundle.X U.X ≫
      K.pair.characteristic := by
    simpa only [act, lift_fst_snd, Category.id_comp] using K.adjoint (fst _ _) (snd _ _)
  refine ⟨horb.smooth_restriction hb K.section_comp, hU, he, ?_⟩
  obtain ⟨ht, hs, hu⟩ := horb
  let := U.adjointAction.onInvariantOpen hU
  let j := liftToOpen K.regular K.pair.sectionMap he
  let t := liftToOpen K.regular (sectionOrbit U.adjointAction K.pair.sectionMap) ht
  constructor
  · intro T c
    exact sectionOrbitGerbe U.adjointAction K.pair.characteristic K.pair.sectionMap
      (openSubschemeι K.regular) j t (fun g x => U.adjointAction.onInvariantOpen_act_comp hU g x)
      hb K.section_comp (liftToOpen_comp _ _ _) (liftToOpen_comp _ _ _) c
  · exact sectionGerbeCoherence U.adjointAction K.pair.characteristic K.pair.sectionMap
      (openSubschemeι K.regular) j t (fun g x => U.adjointAction.onInvariantOpen_act_comp hU g x)
      hb K.section_comp (liftToOpen_comp _ _ _) (liftToOpen_comp _ _ _)

end Langlands.Ngo
