import Langlands.Endoscopy.Cover.CharacterSquare

/-! # A genuine character and its ordinary square -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory

universe u

section
variable {S A V : Type u} [Group S] [Group A] [Group V]
    (R : GroupExtension (rootsOfUnity 2 ℂ) A S) (χ : A →* ℂˣ)
    (hχ : ∀ a, χ (R.inl a) = (a : ℂˣ))

private theorem sign_translate (a b : A) (h : R.rightHom a = R.rightHom b) :
    ∃ ε, a = R.inl ε * b := by
  have hmem : a / b ∈ R.inl.range := by
    rw [R.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_div, h, div_self']
  obtain ⟨ε, hε⟩ := hmem
  exact ⟨ε, div_eq_iff_eq_mul.mp hε.symm⟩

include hχ
private theorem lift_ext {a b : A} (h : R.rightHom a = R.rightHom b) (hc : χ a = χ b) : a = b := by
  obtain ⟨ε, rfl⟩ := sign_translate R a b h
  rw [map_mul, hχ] at hc
  have he : ε = 1 := Subtype.ext (mul_right_cancel (hc.trans (one_mul (χ b)).symm))
  rw [he, map_one, one_mul]

private theorem match_lift (L : S →* ℂˣ) (hs : ∀ l, χ l ^ 2 = L (R.rightHom l))
    (s : S) (v : ℂˣ) (hv : v ^ 2 = L s) : ∃ l, R.rightHom l = s ∧ χ l = v := by
  obtain ⟨l, rfl⟩ := R.rightHom_surjective s
  let ε : rootsOfUnity 2 ℂ := ⟨v / χ l, (mem_rootsOfUnity _ _).mpr (by
    rw [div_pow, hs, hv, div_self'])⟩
  refine ⟨R.inl ε * l, by rw [map_mul, R.rightHom_inl, one_mul], ?_⟩
  rw [map_mul, hχ]
  exact div_mul_cancel _ _

private theorem identify_iff (L : S →* ℂˣ) (hs : ∀ l, χ l ^ 2 = L (R.rightHom l))
    (E : GroupExtension (rootsOfUnity 2 ℂ) V S) (θ : V →* ℂˣ) (hθ : ∀ a, θ (E.inl a) = (a : ℂˣ)) :
    (∀ v, θ v ^ 2 = L (E.rightHom v)) ↔ ∃! e, IdentifiesCharacters R E χ θ e := by
  constructor
  · intro h
    choose f hf hc using fun l => match_lift E θ hθ L h (R.rightHom l) (χ l) (hs l)
    choose g hg hd using fun v => match_lift R χ hχ L hs (E.rightHom v) (θ v) (h v)
    let e : A ≃* V :=
      { toFun := f
        invFun := g
        left_inv := fun l => lift_ext R χ hχ ((hg _).trans (hf l)) ((hd _).trans (hc l))
        right_inv := fun v => lift_ext E θ hθ ((hf _).trans (hg v)) ((hc _).trans (hd v))
        map_mul' := fun a b => lift_ext E θ hθ (by rw [hf, map_mul, map_mul, hf, hf])
          (by rw [hc, map_mul, map_mul, hc, hc]) }
    refine ⟨e, ⟨?_, hf, DFunLike.ext _ _ (fun l => (hc l).symm)⟩, ?_⟩
    · intro z
      exact lift_ext E θ hθ (by change E.rightHom (f _) = _; rw [hf]; simp)
        ((hc _).trans ((hχ z).trans (hθ z).symm))
    · intro e' he'
      apply DFunLike.ext
      intro l
      exact lift_ext E θ hθ ((he'.2.1 l).trans (hf l).symm)
        ((DFunLike.congr_fun he'.2.2 l).symm.trans (hc l).symm)
  · rintro ⟨e, he, _⟩ v
    obtain ⟨l, rfl⟩ := e.surjective v
    rw [he.2.1, ← hs]
    exact congrArg (· ^ 2) (DFunLike.congr_fun he.2.2 l).symm

end

set_option maxHeartbeats 1000000 in
theorem characterSquare : CharacterSquareStatement := by
  intro rel ev Γ M W _ _ _ _ _ ρ q S _ _ L hL hd hcov x t hx U R i r
  have ht : t * t = 1 := by
    rw [← pow_two]
    exact ((hcov.2.2.2.2 2 x).2.2.2 t hx).1
  let z : ordinaryCocycles ρ q := ⟨r.val * r.val, by
    intro a b
    have he : lCocycle t (q a, q b) * lCocycle t (q a, q b) = 1 := by
      change lCocycle (t * t) (q a, q b) = _
      rw [ht]
      rfl
    change r.val (a*b) * r.val (a*b) = r.val a * r.val a * (q a • (r.val b * r.val b))
    rw [r.property, mul_mul_mul_comm, he, mul_one, mul_mul_mul_comm, smul_mul']⟩
  refine ⟨(rel ev ρ q L hL hd hcov 2 x x t t hx hx).1 r, z, fun w => (pow_two _).symm, ?_⟩
  intro χ hχ
  have sq (l) : χ.val l ^ 2 = L z (R.rightHom l) := by
    obtain ⟨p, hp⟩ := U.rightHom_surjective (R.rightHom l)
    obtain ⟨ε, hε⟩ := sign_translate R l (i p) hp.symm
    have hi : χ.val (i p) * χ.val (i p) = L z (U.rightHom p) := by
      obtain ⟨ord, uniq, prod⟩ := (ev ρ q L hL hd).2 p
      have hv := (prod _ _ _ _ _ _ (hχ p) (hχ p)).1
      rw [ht] at hv
      exact uniq _ _ _ _ hv (ord z)
    rw [← hp, hε, map_mul, χ.property, mul_pow,
      show ((rootsOfUnity 2 ℂ).subtype ε) ^ 2 = 1 from (mem_rootsOfUnity _ _).mp ε.property,
      one_mul, pow_two]
    exact hi
  exact ⟨sq, fun E θ hθ => identify_iff R χ.val.toMonoidHom χ.property (L z).toMonoidHom sq E θ hθ⟩

end Langlands.Endoscopy.Cover
