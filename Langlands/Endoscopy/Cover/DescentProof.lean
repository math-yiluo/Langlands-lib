import Langlands.Endoscopy.Cover.Descent

/-! # Descent of anti-genuine functions and genuine characters -/

noncomputable section

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory

universe u v w t r

namespace IsComparingCharacter

variable {B : Type u} {A : Type v} {E : Type w} {Z : Type t} {D : Type r}
  [Group B] [Group A] [Group E] [Group Z] [Group D]
  {C : GroupExtension A E B} {P : GroupExtension Z D B}
  {χ : A →* ℂˣ} {lam : Z →* ℂˣ} {μ : Pullback C.rightHom P.rightHom →* ℂˣ}

private theorem factor {M : Type*} (S : GroupExtension A E B) (f : E → M)
    (hf : ∀ a e, f (S.inl a * e) = f e) : ∃ g : B → M, ∀ e, g (S.rightHom e) = f e := by
  choose lift hl using S.rightHom_surjective
  refine ⟨fun b => f (lift b), fun e => ?_⟩
  have he : lift (S.rightHom e) / e ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_div, hl, div_self']
  obtain ⟨a, ha⟩ := he
  exact (congrArg f (div_eq_iff_eq_mul.mp ha.symm)).trans (hf a e)

/-- Multiplying by the restriction of `μ` through a homomorphism `t` cancels
the multiplier from the first kernel. -/
private theorem transport {M : Type*} [CommMonoid M] (t : ℂˣ →* M)
    (hμ : IsComparingCharacter C P χ lam μ) (f : E → M)
    (hf : ∀ a e, f (C.inl a * e) = t ((χ a)⁻¹) * f e) :
    ∃ g : D → M, (∀ z d, g (P.inl z * d) = t ((lam z)⁻¹) * g d) ∧
      ∀ p : Pullback C.rightHom P.rightHom, g p.val.2 = f p.val.1 * t (μ p) := by
  let S := pullbackExtension C P.rightHom
  let F := fun p : Pullback C.rightHom P.rightHom => f p.val.1 * t (μ p)
  have hF (a) (p) : F (S.inl a * p) = F p := by
    have he : μ (S.inl a) = χ a := hμ.genuine a
    change f (C.inl a * p.val.1) * t (μ (S.inl a * p)) = f p.val.1 * t (μ p)
    rw [hf, map_mul μ, he, map_mul t, mul_mul_mul_comm, ← map_mul t,
      inv_mul_cancel, map_one, one_mul]
  obtain ⟨g, hg⟩ := factor S F hF
  have hp (p : Pullback C.rightHom P.rightHom) : g p.val.2 = f p.val.1 * t (μ p) := hg p
  refine ⟨g, ?_, hp⟩
  intro z d
  obtain ⟨e, he⟩ := C.rightHom_surjective (P.rightHom d)
  let p : Pullback C.rightHom P.rightHom := ⟨(e, d), he⟩
  let k : Pullback C.rightHom P.rightHom :=
    ⟨(1, P.inl z), by change C.rightHom 1 = P.rightHom (P.inl z); simp⟩
  have hk : μ k = (lam z)⁻¹ := hμ.auxiliary z
  change g (k * p).val.2 = t ((lam z)⁻¹) * g p.val.2
  rw [hp, hp, map_mul μ, hk, map_mul t]
  change f (1 * e) * _ = _ * (f e * _)
  rw [one_mul, mul_left_comm]

/-- The inverse transport interchanges the factors and inverts the character. -/
private def reverse (μ : Pullback C.rightHom P.rightHom →* ℂˣ) :
    Pullback P.rightHom C.rightHom →* ℂˣ where
  toFun p := (μ ⟨(p.val.2, p.val.1), Eq.symm p.property⟩)⁻¹
  map_one' := by change (μ 1)⁻¹ = 1; simp
  map_mul' := by
    intro p q
    let s : Pullback P.rightHom C.rightHom → Pullback C.rightHom P.rightHom :=
      fun p => ⟨(p.val.2, p.val.1), Eq.symm p.property⟩
    change (μ (s p * s q))⁻¹ = (μ (s p))⁻¹ * (μ (s q))⁻¹
    rw [map_mul, mul_inv]

private theorem reverse_spec (hμ : IsComparingCharacter C P χ lam μ) :
    IsComparingCharacter P C lam χ (reverse (C := C) (P := P) μ) := by
  constructor
  · intro z
    exact (congrArg Inv.inv (hμ.auxiliary z)).trans (inv_inv _)
  · exact fun a => congrArg Inv.inv (hμ.genuine a)

private theorem forward (hμ : IsComparingCharacter C P χ lam μ)
    (f : antiGenuineSpace C χ) :
    ∃ g : antiGenuineSpace P lam, ∀ p : Pullback C.rightHom P.rightHom,
      g.val p.val.2 = f.val p.val.1 * (μ p : ℂ) := by
  obtain ⟨g, hg, hp⟩ := transport (Units.coeHom ℂ) hμ f.val f.property
  exact ⟨⟨g, hg⟩, hp⟩

private theorem character (hμ : IsComparingCharacter C P χ lam μ)
    (ξ : ExtensionCharacter C χ) :
    ∃ η : ExtensionCharacter P lam, ∀ p : Pullback C.rightHom P.rightHom,
      η.val p.val.2 = ξ.val p.val.1 * (μ p)⁻¹ := by
  have hf (a) (e) : ξ.val (C.inl a * e) = (MonoidHom.id ℂˣ)⁻¹ ((χ a)⁻¹) * ξ.val e := by
    rw [map_mul, ξ.property]
    simp
  obtain ⟨g, hg, hp⟩ := transport (MonoidHom.id ℂˣ)⁻¹ hμ ξ.val hf
  have h (p : Pullback C.rightHom P.rightHom) :
      g p.val.2 = ξ.val p.val.1 * (μ p)⁻¹ := hp p
  have hone : g 1 = 1 := by
    change g (1 : Pullback C.rightHom P.rightHom).val.2 = 1
    rw [h, map_one]
    change ξ.val 1 * _ = 1
    simp
  have hmul (d d' : D) : g (d * d') = g d * g d' := by
    obtain ⟨p, rfl⟩ := (pullbackExtension C P.rightHom).rightHom_surjective d
    obtain ⟨q, rfl⟩ := (pullbackExtension C P.rightHom).rightHom_surjective d'
    change g (p * q).val.2 = g p.val.2 * g q.val.2
    rw [h, h, h, map_mul μ, mul_inv]
    change ξ.val (p.val.1 * q.val.1) * _ = _
    rw [map_mul, mul_mul_mul_comm]
  refine ⟨⟨⟨⟨g, hone⟩, hmul⟩, ?_⟩, h⟩
  intro z
  change g (P.inl z) = lam z
  simpa [hone] using hg z 1

/-- Algebraic descent, with a formula independent of either choice of lift. -/
theorem linear (hμ : IsComparingCharacter C P χ lam μ) :
    ∃ L : antiGenuineSpace C χ ≃ₗ[ℂ] antiGenuineSpace P lam,
      ∀ f (p : Pullback C.rightHom P.rightHom),
        (L f).val p.val.2 = f.val p.val.1 * (μ p : ℂ) := by
  choose F hF using forward hμ
  choose G hG using forward hμ.reverse_spec
  have back (g) (p : Pullback C.rightHom P.rightHom) :
      (G g).val p.val.1 = g.val p.val.2 * (↑(μ p)⁻¹ : ℂ) :=
    hG g ⟨(p.val.2, p.val.1), Eq.symm p.property⟩
  have left : Function.LeftInverse G F := by
    intro f
    apply Subtype.ext
    funext e
    obtain ⟨d, hd⟩ := P.rightHom_surjective (C.rightHom e)
    let p : Pullback C.rightHom P.rightHom := ⟨(e,d), hd.symm⟩
    change (G (F f)).val p.val.1 = f.val p.val.1
    rw [back, hF, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have right : Function.RightInverse G F := by
    intro g
    apply Subtype.ext
    funext d
    obtain ⟨e, he⟩ := C.rightHom_surjective (P.rightHom d)
    let p : Pullback C.rightHom P.rightHom := ⟨(e,d), he⟩
    change (F (G g)).val p.val.2 = g.val p.val.2
    rw [hF, back, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  refine ⟨{ toFun := F
            invFun := G
            left_inv := left
            right_inv := right
            map_add' := ?_
            map_smul' := ?_ }, hF⟩
  · intro f g
    apply Subtype.ext
    funext d
    obtain ⟨e, he⟩ := C.rightHom_surjective (P.rightHom d)
    let p : Pullback C.rightHom P.rightHom := ⟨(e,d), he⟩
    change (F (f + g)).val p.val.2 = (F f).val p.val.2 + (F g).val p.val.2
    rw [hF, hF, hF, ← add_mul]
    rfl
  · intro c f
    apply Subtype.ext
    funext d
    obtain ⟨e, he⟩ := C.rightHom_surjective (P.rightHom d)
    let p : Pullback C.rightHom P.rightHom := ⟨(e,d), he⟩
    change (F (c • f)).val p.val.2 = c * (F f).val p.val.2
    rw [hF, hF, ← mul_assoc]
    rfl

/-- The inverse multiplier transports characters with the given kernel action. -/
theorem characters (hμ : IsComparingCharacter C P χ lam μ) :
    ∃ T : ExtensionCharacter C χ ≃ ExtensionCharacter P lam,
      ∀ ξ (p : Pullback C.rightHom P.rightHom),
        (T ξ).val p.val.2 = ξ.val p.val.1 * (μ p)⁻¹ := by
  choose F hF using character hμ
  choose G hG using character hμ.reverse_spec
  have back (η) (p : Pullback C.rightHom P.rightHom) :
      (G η).val p.val.1 = η.val p.val.2 * μ p := by
    have h : (G η).val p.val.1 = η.val p.val.2 * (μ p)⁻¹⁻¹ :=
      hG η ⟨(p.val.2, p.val.1), Eq.symm p.property⟩
    rwa [inv_inv] at h
  refine ⟨⟨F, G, ?_, ?_⟩, hF⟩
  · intro ξ
    apply Subtype.ext
    apply MonoidHom.ext
    intro e
    obtain ⟨d, hd⟩ := P.rightHom_surjective (C.rightHom e)
    let p : Pullback C.rightHom P.rightHom := ⟨(e,d), hd.symm⟩
    change (G (F ξ)).val p.val.1 = ξ.val p.val.1
    rw [back, hF, mul_assoc, inv_mul_cancel, mul_one]
  · intro η
    apply Subtype.ext
    apply MonoidHom.ext
    intro d
    obtain ⟨e, he⟩ := C.rightHom_surjective (P.rightHom d)
    let p : Pullback C.rightHom P.rightHom := ⟨(e,d), he⟩
    change (F (G η)).val p.val.2 = η.val p.val.2
    rw [hF, back, mul_assoc, mul_inv_cancel, mul_one]

end IsComparingCharacter

theorem descent : DescentStatement.{u, v, w, t, r} := by
  intro B A E Z D _ _ _ _ _ C P χ lam μ hμ
  obtain ⟨L, hL⟩ := hμ.linear
  refine ⟨⟨L, hL, ?_⟩, hμ.characters⟩
  intro f s
  constructor
  · intro h e he
    obtain ⟨d, hd⟩ := P.rightHom_surjective (C.rightHom e)
    have hz : f.val e * (μ ⟨(e, d), hd.symm⟩ : ℂ) = 0 :=
      (hL f ⟨(e, d), hd.symm⟩).symm.trans (h d (hd.symm ▸ he))
    exact (mul_eq_zero.mp hz).resolve_right (μ _).ne_zero
  · intro h d hd
    obtain ⟨e, he⟩ := C.rightHom_surjective (P.rightHom d)
    exact (hL f ⟨(e, d), he⟩).trans (by
      change f.val e * _ = 0
      rw [h e (he.symm ▸ hd), zero_mul])

end Langlands.Endoscopy.Cover
