import Langlands.Ngo.Hitchin.AffineFixedCharacters

/-! # The algebra of an affine cover over an affine base

For an affine morphism `p : Z ⟶ Y` and a map `b₀ : Spec R ⟶ Y`, the pullback of `p` along
`b₀` is the spectrum of the `R`-algebra `coverAlgebra p b₀` of its global functions. An action
of a group on `Z` over `Y` induces an action on this algebra by `R`-algebra maps, and the
algebra points of the base changed fixed group are the fixed Weil points for this action. -/

noncomputable section
universe u w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Cover
variable {Y Z : Scheme.{u}} (p : Z ⟶ Y) [IsAffineHom p] {R : Type u} [CommRing R]
  (b₀ : Spec (CommRingCat.of R) ⟶ Y)

instance isAffine_coverPullback : IsAffine (pullback p b₀) :=
  isAffine_of_isAffineHom (pullback.snd p b₀)

/-- Global functions on the pullback of the cover `p` to the affine base `Spec R`. -/
def coverAlgebra : Type u := Γ(pullback p b₀, ⊤)

instance : CommRing (coverAlgebra p b₀) := inferInstanceAs (CommRing Γ(pullback p b₀, ⊤))

/-- The `R`-algebra structure comes from the projection to `Spec R`. -/
instance : Algebra R (coverAlgebra p b₀) :=
  ((pullback.snd p b₀).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra

omit [IsAffineHom p] in
theorem coverAlgebra_algebraMap :
    CommRingCat.ofHom (algebraMap R (coverAlgebra p b₀)) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (pullback.snd p b₀).appTop :=
  rfl

/-- The pulled back cover is the spectrum of its algebra of global functions. -/
def coverIso : Spec (CommRingCat.of (coverAlgebra p b₀)) ≅ pullback p b₀ :=
  (pullback p b₀).isoSpec.symm

/-- The spectrum of the cover algebra maps to the cover. -/
def coverMap : Spec (CommRingCat.of (coverAlgebra p b₀)) ⟶ Z :=
  (coverIso p b₀).hom ≫ pullback.fst p b₀

@[reassoc] theorem coverIso_hom_snd :
    (coverIso p b₀).hom ≫ pullback.snd p b₀ =
      Spec.map (CommRingCat.ofHom (algebraMap R (coverAlgebra p b₀))) := by
  rw [coverAlgebra_algebraMap, Spec.map_comp, coverIso, Iso.symm_hom,
    ← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv]

/-- The square presenting the pullback of `p` to `Spec R` as a spectrum. -/
theorem isPullback_cover :
    IsPullback (coverMap p b₀) (Spec.map (CommRingCat.ofHom (algebraMap R (coverAlgebra p b₀))))
      p b₀ :=
  IsPullback.of_iso_pullback
    ⟨by rw [coverMap, Category.assoc, pullback.condition, ← coverIso_hom_snd_assoc]⟩
    (coverIso p b₀) rfl (coverIso_hom_snd p b₀)

variable {G : Type u} [Group G] (σ : G →* Aut (Over.mk p))

/-- The automorphism of the pulled back cover induced by the deck transformation of `g`. -/
def coverDeck (g : G) : pullback p b₀ ⟶ pullback p b₀ :=
  pullback.map p b₀ p b₀ (σ g).asIso.hom.left (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id]; exact (Over.w (σ g).asIso.hom).symm) (by simp)

omit [IsAffineHom p] in
@[reassoc] theorem coverDeck_fst (g : G) :
    coverDeck p b₀ σ g ≫ pullback.fst p b₀ = pullback.fst p b₀ ≫ (σ g).asIso.hom.left :=
  pullback.lift_fst _ _ _

omit [IsAffineHom p] in
@[reassoc] theorem coverDeck_snd (g : G) :
    coverDeck p b₀ σ g ≫ pullback.snd p b₀ = pullback.snd p b₀ := by
  rw [coverDeck, pullback.lift_snd, Category.comp_id]

omit [IsAffineHom p] in
theorem coverDeck_one : coverDeck p b₀ σ 1 = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [coverDeck_fst, map_one, Category.id_comp]
    exact Category.comp_id _
  · rw [coverDeck_snd, Category.id_comp]

omit [IsAffineHom p] in
theorem coverDeck_mul (g h : G) :
    coverDeck p b₀ σ (g * h) = coverDeck p b₀ σ h ≫ coverDeck p b₀ σ g := by
  apply pullback.hom_ext
  · rw [coverDeck_fst, Category.assoc, coverDeck_fst, coverDeck_fst_assoc, map_mul]
    rfl
  · rw [coverDeck_snd, Category.assoc, coverDeck_snd, coverDeck_snd]

/-- The induced action on the cover algebra: `g` acts by pullback of functions along the
deck transformation of `g⁻¹`. -/
def coverAction : G →* (coverAlgebra p b₀ →ₐ[R] coverAlgebra p b₀) where
  toFun g :=
    { toRingHom := (coverDeck p b₀ σ g⁻¹).appTop.hom
      commutes' := fun r => by
        change (coverDeck p b₀ σ g⁻¹).appTop.hom ((pullback.snd p b₀).appTop.hom _) =
          (pullback.snd p b₀).appTop.hom _
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, coverDeck_snd] }
  map_one' := by
    ext x
    change (coverDeck p b₀ σ 1⁻¹).appTop.hom x = x
    rw [inv_one, coverDeck_one]
    rfl
  map_mul' g h := by
    ext x
    change (coverDeck p b₀ σ (g * h)⁻¹).appTop.hom x =
      (coverDeck p b₀ σ g⁻¹).appTop.hom ((coverDeck p b₀ σ h⁻¹).appTop.hom x)
    rw [mul_inv_rev, coverDeck_mul, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

omit [IsAffineHom p] in
theorem coverAction_apply (g : G) (x : coverAlgebra p b₀) :
    coverAction p b₀ σ g x = (coverDeck p b₀ σ g⁻¹).appTop.hom x :=
  rfl

/-- On spectra, the action of `g` on the cover algebra covers the deck transformation
of `g⁻¹`. -/
theorem coverAction_spec (g : G) :
    Spec.map (CommRingCat.ofHom (coverAction p b₀ σ g).toRingHom) ≫ coverMap p b₀ =
      coverMap p b₀ ≫ (σ g⁻¹).asIso.hom.left := by
  change Spec.map (coverDeck p b₀ σ g⁻¹).appTop ≫ (pullback p b₀).isoSpec.inv ≫
      pullback.fst p b₀ = ((pullback p b₀).isoSpec.inv ≫ pullback.fst p b₀) ≫ _
  rw [Scheme.isoSpec_inv_naturality_assoc, coverDeck_fst, Category.assoc]

section Restrict
variable {B' : Type u} [CommRing B'] [Algebra R B'] (f : Spec (CommRingCat.of B') ⟶ Z)
  (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B')) ≫ b₀)

/-- A map from the spectrum of an `R`-algebra `B'` to the cover, compatible with `b₀`, as a
map to the pulled back cover. -/
def coverLift : Spec (CommRingCat.of B') ⟶ pullback p b₀ :=
  pullback.lift f (Spec.map (CommRingCat.ofHom (algebraMap R B'))) hf

omit [IsAffineHom p] in
@[reassoc] theorem coverLift_fst : coverLift p b₀ f hf ≫ pullback.fst p b₀ = f :=
  pullback.lift_fst _ _ _

omit [IsAffineHom p] in
@[reassoc] theorem coverLift_snd :
    coverLift p b₀ f hf ≫ pullback.snd p b₀ = Spec.map (CommRingCat.ofHom (algebraMap R B')) :=
  pullback.lift_snd _ _ _

/-- Restriction of functions on the pulled back cover along `f`. -/
def coverRestrict : coverAlgebra p b₀ →ₐ[R] B' where
  toRingHom := (Scheme.ΓSpecIso (CommRingCat.of B')).hom.hom.comp (coverLift p b₀ f hf).appTop.hom
  commutes' r := by
    change (Scheme.ΓSpecIso (CommRingCat.of B')).hom ((coverLift p b₀ f hf).appTop
      ((pullback.snd p b₀).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))) =
        algebraMap R B' r
    have e (y : Γ(Spec (CommRingCat.of R), ⊤)) :
        (coverLift p b₀ f hf).appTop ((pullback.snd p b₀).appTop y) =
          (Spec.map (CommRingCat.ofHom (algebraMap R B'))).appTop y := by
      rw [← coverLift_snd p b₀ f hf, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [e, ΓSpecIso_appTop]
    change algebraMap R B' ((Scheme.ΓSpecIso (CommRingCat.of R)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = _
    rw [Iso.inv_hom_id_apply]

omit [IsAffineHom p] in
theorem coverRestrict_apply (x : coverAlgebra p b₀) :
    coverRestrict p b₀ f hf x =
      (Scheme.ΓSpecIso (CommRingCat.of B')).hom ((coverLift p b₀ f hf).appTop x) :=
  rfl

variable {H : Type u} [Group H] (ι : H →* G) (ρ' : H →* (B' →ₐ[R] B'))

omit [IsAffineHom p] in
/-- If `f` intertwines the deck transformation of `ι h⁻¹` with the spectrum of `ρ' h`, then
restriction along `f` intertwines the actions on functions. -/
theorem coverRestrict_equivariant
    (hfρ : ∀ h, f ≫ (σ (ι h)⁻¹).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (ρ' h).toRingHom) ≫ f)
    (h : H) (x : coverAlgebra p b₀) :
    coverRestrict p b₀ f hf (coverAction p b₀ σ (ι h) x) = ρ' h (coverRestrict p b₀ f hf x) := by
  have key : coverLift p b₀ f hf ≫ coverDeck p b₀ σ (ι h)⁻¹ =
      Spec.map (CommRingCat.ofHom (ρ' h).toRingHom) ≫ coverLift p b₀ f hf := by
    apply pullback.hom_ext
    · rw [Category.assoc, coverDeck_fst, coverLift_fst_assoc, Category.assoc, coverLift_fst, hfρ]
    · rw [Category.assoc, coverDeck_snd, Category.assoc, coverLift_snd, ← Spec.map_comp]
      congr 1
      ext r
      exact ((ρ' h).commutes r).symm
  rw [coverRestrict_apply, coverRestrict_apply, coverAction_apply]
  change (Scheme.ΓSpecIso (CommRingCat.of B')).hom
    ((coverLift p b₀ f hf ≫ coverDeck p b₀ σ (ι h)⁻¹).appTop x) = _
  rw [key, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ΓSpecIso_appTop]
  rfl

end Restrict

variable [Fintype G] {J K V : CommGroupScheme Y} {I : Type w} [Fintype I]
  {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  (E : UnitRestriction p J) (D : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (e : M ≃ₗ[ℤ] Module.Dual ℤ N) (ρ : Representation ℤ G N)
  (Q : PowerCoordinates K V G)

/-- The algebra-point functor of the fixed group base changed to `Spec R` is the fixed Weil
restriction of the contragredient lattice along the cover algebra. -/
def coverFixedPointIso :
    GroupScheme.affinePointFunctor (affineFixedGroup b₀ σ E D b ρ Q) ≅
      FixedWeil.pointFunctor (coverAction p b₀ σ) (contragredient e ρ) :=
  affineFixedPointIso (isPullback_cover p b₀) σ (coverAction p b₀ σ) (coverAction_spec p b₀ σ)
    E D b e ρ Q

end Cover

end Langlands.Ngo.Hitchin
