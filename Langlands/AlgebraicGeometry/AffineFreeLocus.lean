import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.IsSepClosed

/-! # A principal open in a finite group quotient -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AffineFreeLocus

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {G : Type v} [Group G]

/-- The open where `d` is invertible. -/
abbrev base (d : A) : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen d

/-- The inverse image of the principal open. -/
abbrev source (B : Type u) [CommRing B] [Algebra A B] (d : A) : (Spec (.of B)).Opens :=
  Spec.map (CommRingCat.ofHom (algebraMap A B)) ⁻¹ᵁ base d

/-- The restriction of the affine morphism to `D(d)`. -/
def cover (B : Type u) [CommRing B] [Algebra A B] (d : A) :
    (source B d).toScheme ⟶ (base d).toScheme :=
  Spec.map (CommRingCat.ofHom (algebraMap A B)) ∣_ base d

variable (ρ : G →* (B →ₐ[A] B)) (d : A)

/-- The left action on the inverse image, contravariant in the action on functions. -/
def act (g : G) : (source B d).toScheme ⟶ (source B d).toScheme :=
  (Spec.map (CommRingCat.ofHom (ρ g⁻¹).toRingHom)).resLE (source B d) (source B d) (by
    change PrimeSpectrum.basicOpen (algebraMap A B d) ≤
      PrimeSpectrum.basicOpen (ρ g⁻¹ (algebraMap A B d))
    rw [AlgHom.commutes])

@[reassoc (attr := simp)]
theorem act_ι (g : G) : act ρ d g ≫ (source B d).ι =
    (source B d).ι ≫ Spec.map (CommRingCat.ofHom (ρ g⁻¹).toRingHom) :=
  Scheme.Hom.resLE_comp_ι ..

@[simp] theorem act_one : act ρ d 1 = 𝟙 _ := by
  rw [← cancel_mono (source B d).ι, act_ι, inv_one, map_one, Category.id_comp]
  change _ ≫ Spec.map (𝟙 _) = _
  rw [Spec.map_id, Category.comp_id]

@[reassoc] theorem act_mul (g h : G) : act ρ d (g * h) = act ρ d h ≫ act ρ d g := by
  rw [← cancel_mono (source B d).ι, act_ι, Category.assoc, act_ι, act_ι_assoc,
    ← Spec.map_comp, mul_inv_rev, map_mul]
  rfl

@[reassoc (attr := simp)] theorem act_cover (g : G) : act ρ d g ≫ cover B d = cover B d := by
  have e : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (ρ g⁻¹).toRingHom =
      CommRingCat.ofHom (algebraMap A B) := by
    ext a
    exact (ρ g⁻¹).commutes a
  rw [← cancel_mono (base d).ι, Category.assoc, cover, morphismRestrict_ι,
    act_ι_assoc, ← Spec.map_comp, e]

/-- The ordered graph `x ↦ (g x, x)` in the self-pullback. -/
def graph (g : G) : (source B d).toScheme ⟶ pullback (cover B d) (cover B d) :=
  pullback.lift (act ρ d g) (𝟙 _) ((act_cover ρ d g).trans (Category.id_comp _).symm)

@[reassoc (attr := simp)] theorem graph_fst (g : G) :
    graph ρ d g ≫ pullback.fst _ _ = act ρ d g := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem graph_snd (g : G) :
    graph ρ d g ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd ..

/-- Where every nonidentity fixed locus is excluded, the quotient is a finite étale
cover with the given graphs as summands and simply transitive geometric fibres. -/
def FreeLocusStatement : Prop :=
  ∀ {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
    [FaithfulSMul A B] [Module.Finite A B] {G : Type v} [Group G] [Finite G]
    (ρ : G →* (B →ₐ[A] B)) (d : A), d ≠ 0 →
    (∀ b : B, (∀ g, ρ g b = b) → ∃ a, algebraMap A B a = b) →
    (∀ g, g ≠ 1 → algebraMap A B d ∈ Ideal.span (Set.range fun b => ρ g b - b)) →
    IsFinite (cover B d) ∧ Etale (cover B d) ∧ Surjective (cover B d) ∧
    Nonempty (IsColimit (Cofan.mk _ (graph ρ d))) ∧
    ∀ {K : Type w} [Field K] [IsSepClosed K] (x : A →+* K), x d ≠ 0 →
      (∃ y : B →+* K, y.comp (algebraMap A B) = x) ∧
      ∀ y z : B →+* K, y.comp (algebraMap A B) = x → z.comp (algebraMap A B) = x →
        ∃! g : G, y.comp (ρ g⁻¹).toRingHom = z

end Langlands.AlgebraicGeometry.AffineFreeLocus
