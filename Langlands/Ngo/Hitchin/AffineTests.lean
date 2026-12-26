import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-! # Affine tests over the spectrum of a ring -/

noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Ngo.Hitchin.AffineTest

variable {Ω : Type u} [CommRing Ω]

/-- The spectrum of an `Ω`-algebra, as a scheme over `Spec Ω`. -/
abbrev spec (A : CommAlgCat.{u} Ω) : Over (Spec (.of Ω)) :=
  (algSpec (CommRingCat.of Ω)).obj (op A)

theorem exists_iso_mk (R : CommRingCat.{u}) (g : Spec R ⟶ Spec (.of Ω)) :
    ∃ A : CommAlgCat.{u} Ω, Nonempty (spec A ≅ Over.mk g) := by
  let : Algebra Ω R := (Spec.preimage g).hom.toAlgebra
  refine ⟨CommAlgCat.of Ω R, ⟨Over.isoMk (Iso.refl (Spec R)) ?_⟩⟩
  simp only [Iso.refl_hom, Over.mk_hom, algSpec_obj_hom]
  exact (Spec.map_preimage g).symm

theorem exists_iso_of_isAffine (T : Over (Spec (.of Ω))) [IsAffine T.left] :
    ∃ A : CommAlgCat.{u} Ω, Nonempty (spec A ≅ T) := by
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_mk Γ(T.left, ⊤) (T.left.isoSpec.inv ≫ T.hom)
  exact ⟨A, ⟨e ≪≫ Over.isoMk T.left.isoSpec.symm (by simp)⟩⟩

/-- Maps to `T` from the spectra of `Ω`-algebras. -/
def presieve (T : Over (Spec (.of Ω))) : Presieve T :=
  fun Z _ => ∃ A : CommAlgCat.{u} Ω, Nonempty (spec A ≅ Z)

theorem generate_presieve_mem (T : Over (Spec (.of Ω))) :
    Sieve.generate (presieve T) ∈ (Scheme.zariskiTopology.over (Spec (.of Ω))) T := by
  rw [GrothendieckTopology.mem_over_iff]
  refine Scheme.zariskiTopology.superset_covering ?_
    (Scheme.Cover.mem_grothendieckTopology T.left.affineCover)
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  rw [Sieve.overEquiv_iff]
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_mk _ (T.left.affineCover.f i ≫ T.hom)
  apply Sieve.le_generate
  exact ⟨A, ⟨e⟩⟩

theorem isSheafFor (T W : Over (Spec (.of Ω))) :
    Presieve.IsSheafFor (yoneda.obj W) (presieve T) := by
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.zariskiTopology.over (Spec (.of Ω))) (yoneda.obj W)).isSheafFor _
      (generate_presieve_mem T)

/-- Morphisms out of a scheme over `Spec Ω` are determined on affine tests. -/
theorem hom_ext {T W : Over (Spec (.of Ω))} {f₁ f₂ : T ⟶ W}
    (h : ∀ (A : CommAlgCat.{u} Ω) (g : spec A ⟶ T), g ≫ f₁ = g ≫ f₂) : f₁ = f₂ := by
  refine (isSheafFor T W).isSeparatedFor.ext fun Z g hg => ?_
  obtain ⟨A, ⟨e⟩⟩ := hg
  have := h A (e.hom ≫ g)
  simp only [Category.assoc, cancel_epi] at this
  exact this

/-- A family of morphisms on affine tests that is natural in the test glues to a
morphism. -/
theorem exists_glue {T W : Over (Spec (.of Ω))}
    (s : ∀ A : CommAlgCat.{u} Ω, (spec A ⟶ T) → (spec A ⟶ W))
    (hs : ∀ (A A' : CommAlgCat.{u} Ω) (g : spec A' ⟶ spec A) (h : spec A ⟶ T),
      s A' (g ≫ h) = g ≫ s A h) :
    ∃ f : T ⟶ W, ∀ (A : CommAlgCat.{u} Ω) (h : spec A ⟶ T), h ≫ f = s A h := by
  have key : ∀ (A A' : CommAlgCat.{u} Ω) (e : spec A' ≅ spec A) (h : spec A ⟶ T),
      e.inv ≫ s A' (e.hom ≫ h) = s A h := by
    intro A A' e h
    rw [← hs, Iso.inv_hom_id_assoc]
  let x : Presieve.FamilyOfElements (yoneda.obj W) (presieve T) := fun Z g hg =>
    hg.choose_spec.some.inv ≫ s _ (hg.choose_spec.some.hom ≫ g)
  have hx : x.Compatible := by
    intro Z₁ Z₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
    change g₁ ≫ x f₁ h₁ = g₂ ≫ x f₂ h₂
    apply hom_ext
    intro A k
    have h₁' := hs _ A (k ≫ g₁ ≫ (h₁.choose_spec.some).inv) ((h₁.choose_spec.some).hom ≫ f₁)
    have h₂' := hs _ A (k ≫ g₂ ≫ (h₂.choose_spec.some).inv) ((h₂.choose_spec.some).hom ≫ f₂)
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h₁' h₂'
    simp only [x]
    rw [← h₁', ← h₂', w]
  obtain ⟨t, ht, -⟩ := isSheafFor T W x hx
  refine ⟨t, fun A h => ?_⟩
  have : h ≫ t = x h ⟨A, ⟨Iso.refl _⟩⟩ := ht h ⟨A, ⟨Iso.refl _⟩⟩
  rw [this]
  exact key _ _ _ _

end Langlands.Ngo.Hitchin.AffineTest
