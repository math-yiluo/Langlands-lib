import Langlands.Endoscopy.Cover.RootFactor

/-! # Proof of the prime factor formulas on a common torus -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory

universe u v w t z r

section
variable {S : Type u} {A : Type v} {E : Type w} {B : Type t} {Z : Type z} {Y : Type r}
    [Group S] [Group A] [Group E] [Group B] [Group Z] [Group Y]
    {R : GroupExtension A E S} {C : GroupExtension A B S} {P : GroupExtension Z Y S}
    {sign : A →* ℂˣ} {lam : Z →* ℂˣ}

private theorem prime_formula (hd : DescentStatement.{u,v,w,z,r})
    (ν : Pullback R.rightHom P.rightHom →* ℂˣ) (hν : IsComparingCharacter R P sign lam ν)
    (pin : E → ℂ) (hp : pin ∈ genuineSpace R sign) (ε : ℂ) : IsPrimeOnTorus R P pin ν lam ε := by
  obtain ⟨L, hL, _⟩ := (hd S A E Z Y R P sign lam ν hν).1
  let g : antiGenuineSpace R sign := ⟨fun e => ε * (pin e)⁻¹, by
    intro a e
    change ε * (pin (R.inl a * e))⁻¹ = ((sign a)⁻¹ : ℂˣ) * (ε * (pin e)⁻¹)
    rw [hp a e, mul_inv, Units.val_inv_eq_inv_val, mul_left_comm]⟩
  have heq : primeOnTorus R P pin ν ε = (L g).val := by
    funext y
    let h := R.rightHom_surjective (P.rightHom y)
    exact (hL g ⟨(h.choose, y), h.choose_spec⟩).symm
  have hv (p : Pullback R.rightHom P.rightHom) : primeOnTorus R P pin ν ε p.val.2 =
      ε * (pin p.val.1)⁻¹ * (ν p : ℂ) := by rw [heq]; exact hL g p
  refine ⟨heq.symm ▸ (L g).property, hv, ?_, ?_⟩
  · intro y
    have hzero (e : E) (he : R.rightHom e = P.rightHom y) :
        primeOnTorus R P pin ν ε y = 0 ↔ ε = 0 ∨ pin e = 0 := by
      let p : Pullback R.rightHom P.rightHom := ⟨(e, y), he⟩
      change primeOnTorus R P pin ν ε p.val.2 = 0 ↔ ε = 0 ∨ pin p.val.1 = 0
      rw [hv]
      simp
    constructor
    · intro h
      by_cases hε : ε = 0
      · exact Or.inl hε
      exact Or.inr fun e he => ((hzero e he).mp h).resolve_left hε
    · obtain ⟨e, he⟩ := R.rightHom_surjective (P.rightHom y)
      exact fun h => (hzero e he).mpr (h.imp_right fun h' => h' e he)
  · intro pin' ε' c y hp'
    unfold primeOnTorus
    dsimp only
    rw [hp' _ (R.rightHom_surjective (P.rightHom y)).choose_spec, mul_inv, one_mul,
      ← mul_assoc, ← mul_assoc]

private theorem product_restrictions {I : Pullback R.rightHom C.rightHom →* ℂˣ}
    {χ : E →* ℂˣ} {δ : Y →* ℂˣ} {μ : Pullback C.rightHom P.rightHom →* ℂˣ}
    (hI : IsComparingCharacter R C sign sign I) (hμ : IsComparingCharacter C P sign lam μ)
    (h : ∀ (p : Pullback R.rightHom C.rightHom) (a : Pullback C.rightHom P.rightHom),
      p.val.2 = a.val.1 → χ p.val.1 * δ a.val.2 = I p * μ a) :
    IsComparingCharacter R P sign lam (auxiliaryProduct R P χ δ) := by
  constructor
  · intro a
    let p : Pullback R.rightHom C.rightHom :=
      ⟨(R.inl a, 1), by change R.rightHom (R.inl a) = C.rightHom 1; simp⟩
    exact (h p 1 rfl).trans (by rw [map_one, mul_one]; exact hI.genuine a)
  · intro z
    let a : Pullback C.rightHom P.rightHom :=
      ⟨(1, P.inl z), by change C.rightHom 1 = P.rightHom (P.inl z); simp⟩
    exact (h 1 a rfl).trans (by rw [map_one, one_mul]; exact hμ.auxiliary z)

end

/-- The root lift is arbitrary in both factors and can be taken to be the same. -/
theorem rootFactor : RootFactorStatement.{u,v,w,t,z,r} := by
  intro hd hd' S A E B Z Y _ _ _ _ _ _ R C P sign lam
  refine ⟨prime_formula hd', ?_⟩
  intro I hI χ δ μ hμ h
  have hβ := product_restrictions hI hμ h
  refine ⟨hμ, hβ, ?_⟩
  intro pin hp ε
  have hC := prime_formula hd I hI pin hp ε
  have hP := prime_formula hd' _ hβ pin hp ε
  refine ⟨hC, hP, ?_⟩
  intro a
  obtain ⟨e, he⟩ := R.rightHom_surjective (C.rightHom a.val.1)
  let p : Pullback R.rightHom C.rightHom := ⟨(e, a.val.1), he⟩
  let b : Pullback R.rightHom P.rightHom := ⟨(e, a.val.2), he.trans a.property⟩
  have hval : auxiliaryProduct R P χ δ b = I p * μ a := h p a rfl
  change primeOnTorus R P pin _ ε b.val.2 = primeOnTorus R C pin _ ε p.val.2 * _
  rw [hP.2.1 b, hC.2.1 p, hval, Units.val_mul, ← mul_assoc]

end Langlands.Endoscopy.Cover
