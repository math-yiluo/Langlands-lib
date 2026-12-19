import Langlands.Endoscopy.Weighted.CentralProjection.ResidueCount
import Langlands.GroupScheme.FiniteFieldTorsorPoint.LangGroupScheme
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointDescent

/-! # Count the inverse image of the Frobenius-fixed points in two ways -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme.Lie GroupScheme.FiniteFieldTorsorPoint

universe u

private abbrev Fixed {A : Type*} [Group A] (σ : A →* A) := {x : A // σ x = x}

private theorem count_fixed {P Q : Type*} [Group P] [Group Q]
    (f : P →* Q) (σ : P →* P) (τ : Q →* Q) [Finite f.ker]
    (hf : Function.Surjective f) (he : ∀ x, τ (f x) = f (σ x))
    (hLang : ∀ a : P, ∃ b : P, a = b⁻¹ * σ b) :
    Nat.card (Fixed τ) = Nat.card (Fixed σ) := by
  let W := {x : P // τ (f x) = f x}
  choose s hs using hf
  let l : Fixed τ × f.ker → W := fun ⟨x, a⟩ => ⟨s x * a, by
    rw [map_mul, hs, MonoidHom.mem_ker.mp a.property, mul_one, x.property]⟩
  have hl : Function.Bijective l := by
    have hfx (x : Fixed τ) (a : f.ker) : f (l (x, a)).val = x.val := by
      change f (s x * a) = _
      rw [map_mul, hs, MonoidHom.mem_ker.mp a.property, mul_one]
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ h
      have hxy : x = y := Subtype.ext ((hfx x a).symm.trans (h ▸ hfx y b))
      subst y
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
    · rintro ⟨x, hx⟩
      refine ⟨(⟨f x, hx⟩, ⟨(s (f x))⁻¹ * x, ?_⟩), Subtype.ext (mul_inv_cancel_left _ _)⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
  choose b hb using hLang
  have hb' (a : f.ker) : σ (b a) = b a * a := by
    rw [← mul_inv_cancel_left (b a) (σ (b a)), ← hb a]
  let r : Fixed σ × f.ker → W := fun ⟨x, a⟩ => ⟨x * b a, by
    rw [he, map_mul σ, x.property, hb', ← mul_assoc, map_mul f _ (a : P),
      MonoidHom.mem_ker.mp a.property, mul_one]⟩
  have hr : Function.Bijective r := by
    have ha (x : Fixed σ) (a : f.ker) : (r (x, a)).val⁻¹ * σ (r (x, a)).val = a.val := by
      change (x.val * b a)⁻¹ * σ (x.val * b a) = _
      rw [map_mul, x.property, hb', ← mul_assoc x.val, inv_mul_cancel_left]
    constructor
    · rintro ⟨x, a⟩ ⟨y, d⟩ h
      have had : a = d := Subtype.ext ((ha x a).symm.trans (h ▸ ha y d))
      subst d
      exact Prod.ext (Subtype.ext (mul_right_cancel (congrArg Subtype.val h))) rfl
    · rintro ⟨x, hx⟩
      let a : f.ker := ⟨x⁻¹ * σ x, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, ← he, hx, inv_mul_cancel]⟩
      have hsx : σ x = x * a.val := (mul_inv_cancel_left _ _).symm
      refine ⟨(⟨x * (b a)⁻¹, ?_⟩, a), Subtype.ext (inv_mul_cancel_right _ _)⟩
      rw [map_mul, map_inv, hb', hsx, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  have h := (Nat.card_congr (Equiv.ofBijective l hl)).trans
    (Nat.card_congr (Equiv.ofBijective r hr)).symm
  rw [Nat.card_prod, Nat.card_prod] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

variable {k : Type u} [Field k] [Fintype k] (K : Type u) [Field K] [Algebra k K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

private theorem card_fixed : Nat.card (Fixed (residueFrob K G)) = Nat.card (AffinePoints G k) := by
  let i := Algebra.ofId k K
  let β : AffinePoints G k → Fixed (residueFrob K G) := fun x => ⟨affineMap G i x, by
    apply (pointCoordinates G).injective
    rw [residueFrob, pointCoordinates_naturality, pointCoordinates_naturality]
    ext c
    exact (FiniteField.frobeniusAlgHom k K).commutes _⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective β ?_)
  constructor
  · intro x y h
    apply (pointCoordinates G).injective
    have he : affineMap G i x = affineMap G i y := congrArg Subtype.val h
    have h' := congrArg (pointCoordinates G) he
    rw [pointCoordinates_naturality, pointCoordinates_naturality] at h'
    exact AlgHom.ext fun c => (algebraMap k K).injective (DFunLike.congr_fun h' c)
  · rintro ⟨y, hy⟩
    have he := congrArg (pointCoordinates G) hy
    rw [residueFrob, pointCoordinates_naturality] at he
    have hm (c : coordinateAlgebra G) : ∃ t : k, algebraMap k K t = pointCoordinates G y c :=
      mem_range_algebraMap_of_pow_card_eq (k := k) (DFunLike.congr_fun he c)
    choose d hd using hm
    let g : coordinateAlgebra G →ₐ[k] k :=
      { toFun := d
        map_one' := (algebraMap k K).injective (by rw [hd, map_one, map_one])
        map_mul' := fun a b => (algebraMap k K).injective (by rw [map_mul, hd, hd, hd, map_mul])
        map_zero' := (algebraMap k K).injective (by rw [hd, map_zero, map_zero])
        map_add' := fun a b => (algebraMap k K).injective (by rw [map_add, hd, hd, hd, map_add])
        commutes' := fun a => (algebraMap k K).injective (by
          rw [hd]; exact (pointCoordinates G y).commutes a) }
    refine ⟨(pointCoordinates G).symm g, Subtype.ext ((pointCoordinates G).injective ?_)⟩
    change pointCoordinates G (affineMap G i _) = pointCoordinates G y
    rw [pointCoordinates_naturality, Equiv.apply_symm_apply]
    exact AlgHom.ext hd

private theorem lang [IsAlgClosed K] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    (a : AffinePoints G K) : ∃ x, a = x⁻¹ * residueFrob K G x := by
  obtain ⟨x, hx⟩ := exists_eq_inv_mul_frobenius G K a
  rw [ringTestMap_eq_algSpec_map] at hx
  exact ⟨x, hx⟩

theorem residueCount : ResidueCountStatement.{u} := by
  intro k K _ _ _ _ _ G Z H _ _ _ _ _ _ _ f
  let σ := (residueFrob K Z).prodMap (residueFrob K H)
  have hLang (a : AffinePoints Z K × AffinePoints H K) : ∃ b, a = b⁻¹ * σ b := by
    obtain ⟨z, hz⟩ := lang K Z a.1
    obtain ⟨h, hh⟩ := lang K H a.2
    exact ⟨(z, h), Prod.ext hz hh⟩
  let e : Fixed σ ≃ Fixed (residueFrob K Z) × Fixed (residueFrob K H) :=
    { toFun := fun a => (⟨a.val.1, congrArg Prod.fst a.property⟩, ⟨a.val.2, congrArg Prod.snd a.property⟩)
      invFun := fun t => ⟨(t.1.val, t.2.val), Prod.ext t.1.property t.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := f.finiteKer
  rw [← card_fixed K G, count_fixed f.product σ _ f.onto (fun x => f.equivariant x.1 x.2) hLang,
    Nat.card_congr e, Nat.card_prod, card_fixed, card_fixed]

end Langlands.Endoscopy.Weighted.CentralProjection
