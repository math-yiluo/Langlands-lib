import Langlands.Ngo.Counting.CompletedOrbitDescent
import Langlands.Ngo.Counting.CompletedOrbitProof
import Langlands.Ngo.Counting.CompletedSectionsProof

/-! # Descent of the orbit and its conjugation maps -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle ActionStabilizer Endoscopy.StableOrbit Endoscopy.TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open MulAction ValuativeRel TwistedCoset

universe u

namespace CompletedOrbitDescent

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F))
  (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
    Galois.FiniteField.geometricFrobenius 𝓀[F])
  (K : Type u) [Field K] [Algebra F K] [IsGalois F K]
  (G : GroupScheme (Spec (.of F)))

local notation "L" => CompletedField F
local notation "τ" => completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
local notation "B" => G.affinePoints (CommAlgCat.of F K)
local notation "σ" => G.affinePointAut τ

set_option maxHeartbeats 1100000 in
include hFr in
private theorem groupEquiv :
    ∃ E : fixedGroup Gal(K/F) B ≃* rational σ,
      ∀ a, ∃ h : rationalPoints G, a.val = sectionProjection K F ≫ h ∧
        (E a).val = sectionProjection L F ≫ h := by
  let := galoisOnSections K G.X
  let := galoisOnSections L G.X
  obtain ⟨hK, e, ⟨he, _⟩, _⟩ := completedSections F Fr hFr K G.X
  let f : fixedGroup Gal(K/F) B ≃ rational σ := e
  have hex (a : fixedGroup Gal(K/F) B) : ∃ h : rationalPoints G,
      a.val = sectionProjection K F ≫ h ∧ (f a).val = sectionProjection L F ≫ h := by
    obtain ⟨h, ha⟩ := hK.2 a
    exact ⟨h, congrArg Subtype.val ha.symm, (congrArg Subtype.val (congrArg e ha.symm)).trans (he h)⟩
  refine ⟨{ f with map_mul' := ?_ }, hex⟩
  intro a c
  obtain ⟨h, ah, eh⟩ := hex a
  obtain ⟨d, cd, ed⟩ := hex c
  have hd : a * c = (fixedSection K (h * d) : fixedGroup Gal(K/F) B) := by
    apply Subtype.ext
    change a.val * c.val = sectionProjection K F ≫ (h * d)
    rw [ah, cd, MonObj.comp_mul]
  apply Subtype.ext
  change (f (a * c)).val = (f a).val * (f c).val
  rw [hd, eh, ed, ← MonObj.comp_mul]
  exact he (h * d)

end CompletedOrbitDescent

set_option maxHeartbeats 2300000 in
/-- Extending rational sections supplies both maps. Descend the common target
and the stabilizer elements before comparing transporter conjugation. -/
theorem completedOrbitDescent : CompletedOrbitDescentStatement.{u} := by
  intro F _ _ _ _ Fr hFr K _ _ _ _ G _ _ L τ B H σ
  obtain ⟨E, hE⟩ := CompletedOrbitDescent.groupEquiv F Fr hFr K G
  refine ⟨E, hE, ?_⟩
  intro Z _ b
  let := galoisOnSections K Z
  let := actionOnSections K b
  let := galoisOnSections L Z
  let := actionOnSections L b
  obtain ⟨hK, f, ⟨hf, _⟩, _⟩ := completedSections F Fr hFr K Z
  have action (a : fixedGroup Gal(K/F) B) (p q : fixedPoints Gal(K/F) (cover F K ⟶ Z)) :
      a • p.val = q.val ↔ E a • (f p).val = (f q).val := by
    obtain ⟨h, ha, he⟩ := hE a
    obtain ⟨x, rfl⟩ := hK.2 p
    have hx : a • (fixedSection K x).val = (fixedSection K (b.act h x)).val := by
      change b.act a.val _ = sectionProjection K F ≫ b.act h x
      rw [ha, b.naturality]
      rfl
    have hy : E a • (f (fixedSection K x)).val = (f (fixedSection K (b.act h x))).val := by
      rw [hf, hf]
      change b.act (E a).val _ = sectionProjection L F ≫ b.act h x
      rw [he, b.naturality]
      rfl
    rw [hx, hy]
    exact ⟨fun e => congrArg Subtype.val (congrArg f (Subtype.ext e)),
      fun e => congrArg Subtype.val (f.injective (Subtype.ext e))⟩
  refine ⟨fun g y => b.naturality (arrow F L τ) g y, f, hf, action, ?_⟩
  intro x T hT t x₀
  have hx : (f x₀).val = (fixedSection L x).val := hf x
  constructor
  · intro q
    obtain ⟨y, rfl⟩ := hK.2 q
    rw [hx, hf]
    exact (completedOrbit F G Z b x y T hT t K).1
  intro p g hg a z hz
  let q : fixedPoints Gal(K/F) (cover F K ⟶ Z) := ⟨p.val • x₀.val, p.property⟩
  obtain ⟨y, hy⟩ := hK.2 q
  have hp : b.act p.val (fixedSection K x).val = (fixedSection K y).val :=
    congrArg Subtype.val hy.symm
  have hg' : b.act g (fixedSection L x).val = (fixedSection L y).val := by
    change g • (f x₀).val = (f q).val at hg
    rw [hx, ← hy, hf] at hg
    exact hg
  obtain ⟨h, ha, he⟩ := hE (E.symm a.val)
  rw [E.apply_symm_apply] at he
  obtain ⟨d, hd, hed⟩ := hE z
  have hh : b.act h x = x := by
    have hfix := (action (E.symm a.val) x₀ x₀).mpr (by rw [E.apply_symm_apply]; exact a.property)
    apply hK.1
    apply Subtype.ext
    change b.act (E.symm a.val).val (sectionProjection K F ≫ x) = _ at hfix
    change sectionProjection K F ≫ b.act h x = _
    rw [ha] at hfix
    rw [b.naturality]
    exact hfix
  rw [hed, he]
  apply ((completedOrbit F G Z b x y T hT t K).2 p.val hp g hg' h d hh).mp
  rwa [hd, ha] at hz

end Langlands.Ngo.Counting
