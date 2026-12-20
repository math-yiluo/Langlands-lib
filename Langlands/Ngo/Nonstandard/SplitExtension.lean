import Langlands.Ngo.Counting.Semisimplification
import Langlands.Ngo.Nonstandard.Boundary
import Langlands.Geometry.Perverse.OpenIntermediate

/-! # Lifting semisimplifications through intermediate extension -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting

variable {C D : Type*} [Category* C] [Category* D]
    {J : C ⥤ D} {I L R : D ⥤ C} {K K' : C}

/-- A common direct sum of composition factors. -/
def CommonSemisimplification [Preadditive C] (K K' : C) : Prop :=
  ∃ S, Semisimplification K S ∧ Semisimplification K' S

theorem CommonSemisimplification.invariant [Preadditive C] [HasZeroObject C]
    (h : CommonSemisimplification K K') {A : Type*} [Add A] (χ : C → A)
    (hi : ∀ {X Y : C}, (X ≅ Y) → χ X = χ Y)
    (he : ∀ P : ShortComplex C, P.ShortExact → χ P.X₂ = χ P.X₁ + χ P.X₃) :
    χ K = χ K' := by
  obtain ⟨S, h₁, h₂⟩ := h
  exact (h₁.invariant χ hi he).trans (h₂.invariant χ hi he).symm

theorem NoBoundarySubquotients.of_mono (h : NoBoundarySubquotients J K)
    (i : K' ⟶ K) [Mono i] : NoBoundarySubquotients J K' :=
  fun _ _ m p _ hp => h (m ≫ i) p inferInstance hp

theorem NoBoundarySubquotients.of_epi [Abelian C] (h : NoBoundarySubquotients J K)
    (p : K ⟶ K') [Epi p] : NoBoundarySubquotients J K' :=
  fun _ _ m q _ _ => h (pullback.fst p m) (pullback.snd p m ≫ q) inferInstance inferInstance

section
variable [Abelian C] [Abelian D] [J.Additive]

theorem intermediate_additive (hI : IsIntermediateExtension J I) : I.Additive := by
  obtain ⟨e⟩ := hI.1
  have := hI.2.1
  have : (I ⋙ J).Faithful := Functor.Faithful.of_iso e.symm
  have : (I ⋙ J).Additive := Functor.additive_of_iso e.symm
  constructor
  intro X Y f g
  let u := I.map f + I.map g
  suffices f + g = I.preimage u by rw [this, I.map_preimage]
  apply (I ⋙ J).map_injective
  rw [(I ⋙ J).map_add, Functor.comp_map, Functor.comp_map, Functor.comp_map,
    I.map_preimage, J.map_add]

private theorem iso_right {P Q : ShortComplex D} (hp : P.ShortExact) (hq : Q.ShortExact)
    (e : P.X₁ ≅ Q.X₁) (f : P.X₂ ≅ Q.X₂) (he : P.f ≫ f.hom = e.hom ≫ Q.f) :
    Nonempty (P.X₃ ≅ Q.X₃) := by
  have := hp.epi_g
  have := hq.epi_g
  obtain ⟨a, ha⟩ := hp.exact.desc' (f.hom ≫ Q.g) (by rw [← Category.assoc, he]; simp)
  obtain ⟨b, hb⟩ := hq.exact.desc' (f.inv ≫ P.g) (by
    rw [← cancel_epi e.hom, ← Category.assoc, ← he]; simp)
  exact ⟨⟨a, b, by rw [← cancel_epi P.g, ← Category.assoc, ha, Category.assoc, hb]; simp,
    by rw [← cancel_epi Q.g, ← Category.assoc, hb, Category.assoc, ha]; simp⟩⟩

/-- Lift the subobject of an exact sequence by the image of the adjoint map.
The right term is then obtained by taking the cokernel. -/
theorem lift_short_exact (a : L ⊣ J) (b : J ⊣ R) [IsIso a.unit]
    (P : ShortComplex D) (hp : P.ShortExact) (e : J.obj K ≅ P.X₂) :
    ∃ (A : C) (m : A ⟶ K), Mono m ∧ Nonempty (J.obj A ≅ P.X₁) ∧
      Nonempty (J.obj (cokernel m) ≅ P.X₃) := by
  have := a.isRightAdjoint
  have := b.isLeftAdjoint
  have := hp.mono_f
  let i := P.f ≫ e.inv
  let f := (a.homEquiv _ _).symm i
  let u := a.unit.app P.X₁ ≫ J.map (factorThruImage f)
  have hu : u ≫ J.map (image.ι f) = i := by
    dsimp only [u]
    rw [Category.assoc, ← J.map_comp, image.fac]
    exact (a.homEquiv _ K).apply_symm_apply i
  have : Mono u := mono_of_mono_fac hu
  have : Epi u := by unfold u; infer_instance
  have : IsIso u := isIso_of_mono_of_epi u
  refine ⟨_, image.ι f, inferInstance, ⟨(asIso u).symm⟩, ?_⟩
  have hq : (ShortComplex.mk _ _ (cokernel.condition (image.ι f))).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  apply iso_right (hq.map_of_exact J) hp (asIso u).symm e
  change J.map (image.ι f) ≫ e.hom = inv u ≫ P.f
  rw [← cancel_epi u, ← Category.assoc, hu, ← Category.assoc, IsIso.hom_inv_id]
  simp [i]

set_option maxHeartbeats 800000 in
/-- A semisimplification on the open lifts to its intermediate extension
provided the original object has no nonzero boundary subquotient. -/
theorem lift_semisimplification (hi : IsOpenIntermediate J I)
    (hk : NoBoundarySubquotients J K) {S : D} (hs : Semisimplification (J.obj K) S) :
    Semisimplification K (I.obj S) := by
  obtain ⟨hI, L, R, a, b, _, _, _, _, _⟩ := hi
  have := a.isRightAdjoint
  have := b.isLeftAdjoint
  have := intermediate_additive hI
  have changeObj (X : C) (Y : D) (e : J.obj X ≅ Y) (hx : NoBoundarySubquotients J X) :
      Nonempty (X ≅ I.obj Y) := by
    obtain ⟨f⟩ := hI.2.2.2.2.1 X hx.noBoundary
    exact ⟨f ≪≫ I.mapIso e⟩
  refine hs (fun Y T => ∀ (X : C), (J.obj X ≅ Y) → NoBoundarySubquotients J X →
    Semisimplification X (I.obj T)) ?_ ?_ ?_ ?_ K (Iso.refl _) hk
  · intro Y hY X e hx
    obtain ⟨f⟩ := changeObj X Y e hx
    have hz := hx (𝟙 X) (𝟙 X) inferInstance inferInstance (hY.of_iso e)
    exact (Semisimplification.zero hz).iso (Iso.refl _) f
  · intro Y hY X e hx
    obtain ⟨f⟩ := changeObj X Y e hx
    have := hI.2.2.2.2.2.1 Y hY
    exact (Semisimplification.simple (Simple.of_iso f)).iso (Iso.refl _) f
  · intro Y T Y' T' f g ih X e hx
    exact (ih X (e ≪≫ f.symm) hx).iso (Iso.refl _) (I.mapIso g)
  · intro P Q hp hq h₁ h₃ X e hx
    obtain ⟨A, m, _, ⟨u⟩, ⟨v⟩⟩ := lift_short_exact a b P hp e
    have ht : (ShortComplex.mk _ _ (cokernel.condition m)).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    exact Semisimplification.split ht (hq.map I) (h₁ A u (hx.of_mono m))
      (h₃ _ v (hx.of_epi (cokernel.π m)))

omit [J.Additive] in
theorem commonSemisimplification_iff (hi : IsOpenIntermediate J I)
    (hk : NoBoundarySubquotients J K) (hk' : NoBoundarySubquotients J K') :
    CommonSemisimplification K K' ↔ CommonSemisimplification (J.obj K) (J.obj K') := by
  have : J.IsRightAdjoint := by
    obtain ⟨_, _, _, a, _⟩ := hi
    exact a.isRightAdjoint
  have := J.additive_of_preserves_binary_products
  constructor
  · rintro ⟨S, h, h'⟩
    obtain ⟨hI, _, _, a, b, _⟩ := hi
    have := a.isRightAdjoint
    have := b.isLeftAdjoint
    have hex : ∀ P : ShortComplex C, P.ShortExact → (P.map J).ShortExact :=
      fun _ hp => hp.map_of_exact J
    exact ⟨_, h.restrict J hex hI, h'.restrict J hex hI⟩
  · rintro ⟨S, h, h'⟩
    exact ⟨_, lift_semisimplification hi hk h, lift_semisimplification hi hk' h'⟩

end

end Langlands.Ngo.Nonstandard
