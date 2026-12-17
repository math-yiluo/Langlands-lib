import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! # Gluing morphisms along an elementary distinguished square -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.NisnevichSquare

section Pair

variable {X A₁ A₂ : Scheme.{u}} (g₁ : A₁ ⟶ X) (g₂ : A₂ ⟶ X)

/-- The two morphisms `g₁` and `g₂`, indexed by `WalkingPair`. -/
def pairArrows : (k : WalkingPair) → pairFunction A₁ A₂ k ⟶ X :=
  fun k ↦ WalkingPair.casesOn (motive := fun k ↦ pairFunction A₁ A₂ k ⟶ X) k g₁ g₂

lemma pair_mem_fppfPrecoverage [Flat g₁] [LocallyOfFinitePresentation g₁] [Flat g₂]
    [LocallyOfFinitePresentation g₂] (hcov : ∀ x, x ∈ Set.range g₁ ∨ x ∈ Set.range g₂) :
    Presieve.ofArrows (pairFunction A₁ A₂) (pairArrows g₁ g₂) ∈ Scheme.fppfPrecoverage X := by
  rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun x ↦ ?_, fun k ↦ ?_⟩
  · rcases hcov x with h | h
    exacts [⟨.left, h⟩, ⟨.right, h⟩]
  · cases k
    exacts [⟨(inferInstance : Flat g₁), (inferInstance : LocallyOfFinitePresentation g₁)⟩,
      ⟨(inferInstance : Flat g₂), (inferInstance : LocallyOfFinitePresentation g₂)⟩]

lemma isSheafFor_yoneda_of_mem {ι : Type*} {A : ι → Scheme.{u}} (g : ∀ k, A k ⟶ X)
    (h : Presieve.ofArrows A g ∈ Scheme.fppfPrecoverage X) (Y : Scheme.{u}) :
    (Presieve.ofArrows A g).IsSheafFor (yoneda.obj Y) := by
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
    (yoneda.obj Y)).isSheafFor _ (Precoverage.generate_mem_toGrothendieck h)

variable [Flat g₁] [LocallyOfFinitePresentation g₁] [Flat g₂] [LocallyOfFinitePresentation g₂]

/-- Morphisms out of `X` are determined by their restrictions along two jointly surjective
flat morphisms locally of finite presentation. -/
lemma hom_ext_of_pair (hcov : ∀ x, x ∈ Set.range g₁ ∨ x ∈ Set.range g₂) {Y : Scheme.{u}}
    {a b : X ⟶ Y} (h₁ : g₁ ≫ a = g₁ ≫ b) (h₂ : g₂ ≫ a = g₂ ≫ b) : a = b := by
  have hS := isSheafFor_yoneda_of_mem (pairArrows g₁ g₂) (pair_mem_fppfPrecoverage g₁ g₂ hcov) Y
  rw [Presieve.isSheafFor_arrows_iff_pullbacks] at hS
  obtain ⟨t, -, huniq⟩ := hS (fun k ↦ pairArrows g₁ g₂ k ≫ a) (by
    intro k l
    change pullback.fst _ _ ≫ pairArrows g₁ g₂ k ≫ a = pullback.snd _ _ ≫ pairArrows g₁ g₂ l ≫ a
    rw [pullback.condition_assoc])
  have ha := huniq a (fun k ↦ rfl)
  have hb := huniq b (fun k ↦ by cases k; exacts [h₁.symm, h₂.symm])
  rw [ha, hb]

/-- Morphisms out of `X` glue from compatible morphisms on two jointly surjective flat morphisms
locally of finite presentation. -/
lemma exists_glue_of_pair (hcov : ∀ x, x ∈ Set.range g₁ ∨ x ∈ Set.range g₂) {Y : Scheme.{u}}
    (a₁ : A₁ ⟶ Y) (a₂ : A₂ ⟶ Y)
    (h₁₁ : pullback.fst g₁ g₁ ≫ a₁ = pullback.snd g₁ g₁ ≫ a₁)
    (h₁₂ : pullback.fst g₁ g₂ ≫ a₁ = pullback.snd g₁ g₂ ≫ a₂)
    (h₂₂ : pullback.fst g₂ g₂ ≫ a₂ = pullback.snd g₂ g₂ ≫ a₂) :
    ∃ a : X ⟶ Y, g₁ ≫ a = a₁ ∧ g₂ ≫ a = a₂ := by
  have hS := isSheafFor_yoneda_of_mem (pairArrows g₁ g₂) (pair_mem_fppfPrecoverage g₁ g₂ hcov) Y
  rw [Presieve.isSheafFor_arrows_iff_pullbacks] at hS
  let x : (k : WalkingPair) → pairFunction A₁ A₂ k ⟶ Y :=
    fun k ↦ WalkingPair.casesOn (motive := fun k ↦ pairFunction A₁ A₂ k ⟶ Y) k a₁ a₂
  obtain ⟨t, ht, -⟩ := hS x (by
    intro k l
    cases k <;> cases l
    · exact h₁₁
    · exact h₁₂
    · have := (pullbackSymmetry g₂ g₁).hom ≫= h₁₂
      simp only [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc] at this
      exact this.symm
    · exact h₂₂)
  exact ⟨t, ht .left, ht .right⟩

end Pair

section Square

variable {S U D Z : Scheme.{u}} (u : U ⟶ S) (d : D ⟶ S) (z : Z ⟶ S)

/-- Two morphisms to `D` which agree over `S` and factor through `Z` there coincide, when the base
change of `d` to `Z` is an isomorphism. -/
lemma eq_of_comp_eq [IsIso (pullback.snd d z)] {T : Scheme.{u}} (q₁ q₂ : T ⟶ D) (t : T ⟶ Z)
    (h₁ : q₁ ≫ d = t ≫ z) (h₂ : q₂ ≫ d = t ≫ z) : q₁ = q₂ := by
  have key : ∀ (q : T ⟶ D), q ≫ d = t ≫ z →
      q = t ≫ inv (pullback.snd d z) ≫ pullback.fst d z := by
    intro q h
    have : pullback.lift q t h = t ≫ inv (pullback.snd d z) := by
      rw [← cancel_mono (pullback.snd d z)]
      simp
    rw [← Category.assoc, ← this, pullback.lift_fst]
  rw [key q₁ h₁, key q₂ h₂]

lemma range_subset_range [IsIso (pullback.snd d z)] : Set.range z ⊆ Set.range d := by
  have : z = (inv (pullback.snd d z) ≫ pullback.fst d z) ≫ d := by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  rw [this, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

variable [IsOpenImmersion u] [Etale d] [IsIso (pullback.snd d z)]
  (hcov : ∀ s, s ∈ Set.range u ∨ s ∈ Set.range z)
include hcov

omit [IsOpenImmersion u] [Etale d] in
lemma cover_pullback {X : Scheme.{u}} (f : X ⟶ S) :
    ∀ x, x ∈ Set.range (pullback.fst f u) ∨ x ∈ Set.range (pullback.fst f d) := by
  intro x
  rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst]
  rcases hcov (f x) with h | h
  · exact Or.inl h
  · exact Or.inr (range_subset_range d z h)

/-- Morphisms out of a scheme over `S` are determined by their restrictions over `U` and over
`D`. -/
lemma hom_ext {X Y : Scheme.{u}} (f : X ⟶ S) {a b : X ⟶ Y}
    (hU : pullback.fst f u ≫ a = pullback.fst f u ≫ b)
    (hD : pullback.fst f d ≫ a = pullback.fst f d ≫ b) : a = b :=
  hom_ext_of_pair _ _ (cover_pullback u d z hcov f) hU hD

/-- Morphisms out of a scheme `X` over `S` glue from morphisms out of `X ×_S U` and `X ×_S D`
which agree on `(X ×_S U) ×_X (X ×_S D)`. -/
lemma exists_glue {X Y : Scheme.{u}} (f : X ⟶ S) (a : pullback f u ⟶ Y) (b : pullback f d ⟶ Y)
    (h : pullback.fst (pullback.fst f u) (pullback.fst f d) ≫ a =
      pullback.snd (pullback.fst f u) (pullback.fst f d) ≫ b) :
    ∃ c : X ⟶ Y, pullback.fst f u ≫ c = a ∧ pullback.fst f d ≫ c = b := by
  set gU := pullback.fst f u
  set gD := pullback.fst f d
  refine exists_glue_of_pair gU gD (cover_pullback u d z hcov f) a b ?_ h ?_
  · rw [(cancel_mono gU).1 pullback.condition]
  -- compatibility on `X_D ×_X X_D`, covered by the diagonal and the part over `U`
  set p₁ := pullback.fst gD gD
  set p₂ := pullback.snd gD gD
  set r : pullback gD gD ⟶ S := p₁ ≫ gD ≫ f
  set gW := pullback.fst r u
  have hcovW : ∀ w, w ∈ Set.range gW ∨ w ∈ Set.range (pullback.diagonal gD) := by
    intro w
    rcases hcov (r w) with hw | hw
    · left
      rw [Scheme.Pullback.range_fst]
      exact hw
    · right
      have hw' : w ∈ Set.range (pullback.fst r z) := by
        rw [Scheme.Pullback.range_fst]
        exact hw
      set gZ := pullback.fst r z
      have h12 : gZ ≫ p₁ = gZ ≫ p₂ := by
        apply pullback.hom_ext
        · exact gZ ≫= (pullback.condition : p₁ ≫ gD = p₂ ≫ gD)
        · simp only [Category.assoc]
          apply eq_of_comp_eq d z _ _ (pullback.snd r z)
          · rw [← pullback.condition (f := r) (g := z)]
            simp only [Category.assoc, r, gZ, gD, p₁]
            exact _ ≫= _ ≫= (pullback.condition (f := f) (g := d)).symm
          · rw [← pullback.condition (f := r) (g := z)]
            simp only [Category.assoc, r, gZ, gD, p₁, p₂]
            exact _ ≫= ((_ ≫= (pullback.condition (f := f) (g := d)).symm).trans
              (pullback.condition_assoc (f := pullback.fst f d) (g := pullback.fst f d) f).symm)
      have hfac : gZ = (gZ ≫ p₁) ≫ pullback.diagonal gD := by
        apply pullback.hom_ext
        · simp [p₁]
        · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
          exact h12.symm
      obtain ⟨y, rfl⟩ := hw'
      exact ⟨(gZ ≫ p₁) y, by rw [← Scheme.Hom.comp_apply, ← hfac]⟩
  refine hom_ext_of_pair gW (pullback.diagonal gD) hcovW ?_ ?_
  · -- over `U` both composites factor through `X_U`
    have hℓ : (gW ≫ p₁ ≫ gD) ≫ f = pullback.snd r u ≫ u := by
      simp only [Category.assoc]
      exact pullback.condition
    set ℓ : pullback r u ⟶ pullback f u := pullback.lift (gW ≫ p₁ ≫ gD) (pullback.snd r u) hℓ
    have hm : ∀ q : pullback gD gD ⟶ pullback f d, q ≫ gD = p₁ ≫ gD →
        gW ≫ q ≫ b = ℓ ≫ a := by
      intro q hq
      have hc : ℓ ≫ gU = (gW ≫ q) ≫ gD := by
        simp only [ℓ, gU, pullback.lift_fst, Category.assoc, hq]
      have := pullback.lift ℓ (gW ≫ q) hc ≫= h
      simp only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] at this
      rw [this, Category.assoc]
    rw [hm p₁ rfl, hm p₂ pullback.condition.symm]
  · simp [p₁, p₂]

end Square

end Langlands.AlgebraicGeometry.NisnevichSquare
