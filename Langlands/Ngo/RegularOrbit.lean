import Langlands.Ngo.KostantSection
import Langlands.Ngo.LieRegular
import Langlands.GroupScheme.SectionOrbitStabilizer
import Langlands.GroupScheme.SchemeActionRationalOrbit

/-! # The orbit of the Kostant section and geometric conjugacy -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.SchemeAction
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

section

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    (b : SchemeAction G Z) (ε : C ⟶ Z) (U : Z.left.Opens)

/-- The orbit of a family maps smoothly and surjectively onto the given open. -/
def SmoothSectionOrbit : Prop :=
  ∃ h : Set.range (sectionOrbit b ε).left ⊆ U,
    Smooth (liftToOpen U (sectionOrbit b ε) h).left ∧
    Surjective (liftToOpen U (sectionOrbit b ε) h).left

variable {b ε U} {χ : Z ⟶ C}

theorem SmoothSectionOrbit.smooth (h : SmoothSectionOrbit b ε U) :
    Smooth (sectionOrbit b ε).left := by
  obtain ⟨hr, hs, _⟩ := h
  rw [← liftToOpen_comp U (sectionOrbit b ε) hr, Over.comp_left]
  have : IsOpenImmersion (openSubschemeι U).left := inferInstanceAs (IsOpenImmersion U.ι)
  infer_instance

/-- Evaluate at the identity of the acting group. -/
theorem SmoothSectionOrbit.range_section (h : SmoothSectionOrbit b ε U) :
    Set.range ε.left ⊆ U := by
  obtain ⟨hr, _, _⟩ := h
  have he : lift (1 : C ⟶ G.X) (𝟙 C) ≫ sectionOrbit b ε = ε := by
    rw [sectionOrbit, b.naturality, lift_fst, lift_snd_assoc, Category.id_comp, act_one]
  intro x hx
  obtain ⟨t, rfl⟩ := hx
  apply hr
  exact ⟨(lift (1 : C ⟶ G.X) (𝟙 C)).left t, congrArg (fun f => f.left t) he⟩

/-- The parameter of every translate of the section is its value under `χ`. -/
theorem sectionOrbit_comp_of_invariant (hb : b.hom ≫ χ = snd G.X Z ≫ χ)
    (hε : ε ≫ χ = 𝟙 C) : sectionOrbit b ε ≫ χ = snd G.X C := by
  rw [sectionOrbit, SchemeAction.act, Category.assoc, hb, lift_snd_assoc, Category.assoc,
    hε, Category.comp_id]

variable {K : Type u} [Field K] [IsAlgClosed K] {j : Spec (CommRingCat.of K) ⟶ S}

/-- A geometric point of the open is a translate of the section at its parameter. -/
theorem SmoothSectionOrbit.exists_translate (h : SmoothSectionOrbit b ε U)
    (hb : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (x : Over.mk j ⟶ Z) (hx : Set.range x.left ⊆ U) :
    ∃ g : Over.mk j ⟶ G.X, b.act g ((x ≫ χ) ≫ ε) = x := by
  obtain ⟨hr, hs, hj⟩ := h
  let f := liftToOpen U (sectionOrbit b ε) hr
  let y := liftToOpen U x hx
  obtain ⟨z, hz⟩ := exists_rationalPoint_lift_of_mem_range f.left y.left
    (f.left.surjective (y.left (IsLocalRing.closedPoint K)))
  let a : Over.mk j ⟶ G.X ⊗ C := Over.homMk z (by
    rw [← Over.w f, ← Category.assoc, hz]
    exact Over.w y)
  have ha : a ≫ f = y := Over.OverMorphism.ext hz
  have he : a ≫ sectionOrbit b ε = x := by
    rw [← liftToOpen_comp U (sectionOrbit b ε) hr, ← Category.assoc, ha]
    exact liftToOpen_comp _ _ _
  have hc : x ≫ χ = a ≫ snd G.X C := by
    rw [← he, Category.assoc, sectionOrbit_comp_of_invariant hb hε]
  refine ⟨a ≫ fst G.X C, ?_⟩
  rw [hc, Category.assoc, ← b.naturality]
  exact he

/-- The geometric fibres inside the open are single orbits. -/
theorem SmoothSectionOrbit.conjugate (h : SmoothSectionOrbit b ε U)
    (hb : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (x y : Over.mk j ⟶ Z) (hx : Set.range x.left ⊆ U) (hy : Set.range y.left ⊆ U)
    (hxy : x ≫ χ = y ≫ χ) : ∃ g : Over.mk j ⟶ G.X, b.act g x = y := by
  obtain ⟨g, hg⟩ := h.exists_translate hb hε x hx
  obtain ⟨g', hg'⟩ := h.exists_translate hb hε y hy
  refine ⟨g' * g⁻¹, ?_⟩
  rw [hxy] at hg
  rw [← hg, ← b.act_mul, inv_mul_cancel_right, hg']

end

/-- Geometric conjugacy in the original adjoint representation on dual numbers. -/
theorem SmoothSectionOrbit.adjoint_conjugate
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (h : SmoothSectionOrbit b ε (lieRegular p b))
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε)
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (x y : Additive (lieKernel G K))
    (hx : Set.range (Lie.vectorPoints G K x).left ⊆ lieRegular p b)
    (hy : Set.range (Lie.vectorPoints G K y).left ⊆ lieRegular p b)
    (hxy : Lie.vectorPoints G K x ≫ χ = Lie.vectorPoints G K y ≫ χ) :
    ∃ g : Lie.AffinePoints G K, adjoint G K g x = y := by
  obtain ⟨g, hg⟩ := h.conjugate (j := Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (hχ.adjoint_hom b hb) hε.1 (Lie.vectorPoints G K x) (Lie.vectorPoints G K y) hx hy hxy
  exact ⟨g, (Lie.vectorPoints G K).injective ((hb K g x).symm.trans hg)⟩

/-- Ngô §1.2, Lemma 1.2.3, with the homogeneous fibres expressed by the
smooth surjective orbit map of the Kostant section. -/
def RegularOrbitStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
      Smooth (regularCharacteristicMap p b χ).left ∧ SmoothSectionOrbit b ε (lieRegular p b)

end Langlands.Ngo
