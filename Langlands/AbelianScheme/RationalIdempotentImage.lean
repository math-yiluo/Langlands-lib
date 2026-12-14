import Langlands.AbelianVariety.FiniteField.RationalEndomorphismSemisimple

/-! # The image of a rational idempotent on an abelian variety -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] {A B : AbelianScheme (Spec (.of k))}

/-- A rational splitting with an integral closed immersion as its section. -/
structure RationalIdempotentImage (e : End0 A) where
  image : AbelianScheme (Spec (.of k))
  inclusion : image ⟶ A
  closed : IsClosedImmersion (hom inclusion)
  projection : Hom0 A image
  fac : comp0 A image A projection (homToHom0 inclusion) = e.asHom
  retract : comp0 image A image (homToHom0 inclusion) projection = id0 image

namespace RationalIdempotentImage

private theorem rational_left_inverse (f : A ⟶ B) (g : B ⟶ A) (m : ℕ) (hm : 0 < m)
    (h : f ≫ g = m • 𝟙 A) :
    comp0 A B A (homToHom0 f) ((m : ℚ)⁻¹ • homToHom0 g) = id0 A := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [map_smul, comp0_homToHom0, h, map_nsmul, homToHom0_id,
    ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hm']

private theorem retract_of_fac (e : End0 A) (he : IsIdempotentElem e)
    (q : Hom0 A B) (j : Hom0 B A) (s : Hom0 B A) (t : Hom0 A B)
    (h : comp0 A B A q j = e.asHom) (hs : comp0 B A B s q = id0 B)
    (ht : comp0 B A B j t = id0 B) : comp0 B A B j q = id0 B := by
  have he' : comp0 A A A e.asHom e.asHom = e.asHom :=
    congrArg CategoryTheory.End.asHom he.eq
  have hq : comp0 B A A s e.asHom = j := by
    rw [← h, ← comp0_assoc, hs, id0_comp0]
  have hj : comp0 A A B e.asHom t = q := by
    rw [← h, comp0_assoc, ht, comp0_id0]
  rw [← hq, ← hj, comp0_assoc, ← comp0_assoc e.asHom, he', hj, hs]

/-- Clear denominators before taking the schematic image. -/
theorem nonempty (e : End0 A) (he : IsIdempotentElem e) : Nonempty (RationalIdempotentImage e) := by
  obtain ⟨a, ha, f, hf⟩ := Rationalization.exists_integral_multiple e.asHom
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  obtain ⟨I, p, j, hp, hj, h⟩ := schematicImageFactorization f
  let q := (a : ℚ)⁻¹ • homToHom0 p
  have hq : comp0 A I A q (homToHom0 j) = e.asHom := by
    unfold q
    rw [map_smul, LinearMap.smul_apply, comp0_homToHom0, h]
    have hf' : homToHom0 f = (a : ℚ) • e.asHom := by rw [Int.cast_smul_eq_zsmul]; exact hf
    rw [hf', inv_smul_smul₀ ha']
  obtain ⟨s, m, hm, hs⟩ := surjectiveHomQuasiSection k A I p hp
  obtain ⟨t, n, hn, ht⟩ := exists_quasiRetraction_of_isClosedImmersion j
  refine ⟨I, j, hj, q, hq, retract_of_fac e he q _
    ((a : ℚ) • ((m : ℚ)⁻¹ • homToHom0 s)) _ hq ?_ (rational_left_inverse j t n hn ht)⟩
  unfold q
  rw [map_smul, map_smul, LinearMap.smul_apply, inv_smul_smul₀ ha', map_smul,
    LinearMap.smul_apply, ← map_smul (comp0 I A I (homToHom0 s))]
  exact rational_left_inverse s p m hm hs

variable {e : End0 A} (I : RationalIdempotentImage e)

/-- The rational inclusion of the image. -/
abbrev j : Hom0 I.image A := homToHom0 I.inclusion

theorem inclusion_fixed : comp0 _ _ _ I.j e.asHom = I.j := by
  rw [← I.fac, ← comp0_assoc, show comp0 _ _ _ I.j I.projection = _ from I.retract,
    id0_comp0]

variable {R : Type*} [Ring R] (ρ : R →+* End0 A) (hρ : ∀ a, Commute e (ρ a))

include hρ in
private theorem intertwine (a : R) :
    comp0 _ _ _ (comp0 _ _ _ I.j (ρ a).asHom) e.asHom = comp0 _ _ _ I.j (ρ a).asHom := by
  have ha : comp0 _ _ _ (ρ a).asHom e.asHom = comp0 _ _ _ e.asHom (ρ a).asHom :=
    congrArg CategoryTheory.End.asHom (hρ a).eq
  rw [comp0_assoc, ha, ← comp0_assoc, I.inclusion_fixed]

/-- Restriction of a commuting action to the image. -/
def restrictAction (hρ : ∀ a, Commute e (ρ a)) : R →+* End0 I.image where
  toFun a := CategoryTheory.End.of (comp0 _ _ _ (comp0 _ _ _ I.j (ρ a).asHom) I.projection)
  map_zero' := by
    apply CategoryTheory.End.ext
    rw [map_zero]
    change comp0 _ _ _ (comp0 _ _ _ I.j 0) I.projection = 0
    rw [map_zero, map_zero, LinearMap.zero_apply]
  map_one' := by
    apply CategoryTheory.End.ext
    rw [map_one]
    change comp0 _ _ _ (comp0 _ _ _ I.j (id0 A)) I.projection = id0 _
    rw [comp0_id0]
    exact I.retract
  map_add' a b := by
    apply CategoryTheory.End.ext
    rw [map_add]
    change comp0 _ _ _ (comp0 _ _ _ I.j ((ρ a).asHom + (ρ b).asHom)) I.projection = _
    rw [map_add, map_add, LinearMap.add_apply]
    rfl
  map_mul' a b := by
    apply CategoryTheory.End.ext
    rw [map_mul]
    let t := fun a => comp0 _ _ _ I.j (ρ a).asHom
    change comp0 _ _ _ (comp0 _ _ _ I.j (comp0 _ _ _ (ρ b).asHom (ρ a).asHom)) I.projection =
      comp0 _ _ _ (comp0 _ _ _ (t b) I.projection) (comp0 _ _ _ (t a) I.projection)
    unfold t j
    rw [← comp0_assoc _ _ I.projection, ← comp0_assoc _ _ (ρ a).asHom,
      comp0_assoc _ I.projection, ← comp0_assoc I.projection, I.fac,
      ← comp0_assoc _ e.asHom, I.intertwine ρ hρ b]

theorem restrictAction_inclusion (a : R) :
    comp0 _ _ _ (I.restrictAction ρ hρ a).asHom I.j = comp0 _ _ _ I.j (ρ a).asHom := by
  change comp0 _ _ _ (comp0 _ _ _ (comp0 _ _ _ I.j (ρ a).asHom) I.projection)
    (homToHom0 I.inclusion) = _
  rw [comp0_assoc, I.fac, I.intertwine ρ hρ a]

end RationalIdempotentImage
end Langlands.AbelianScheme
