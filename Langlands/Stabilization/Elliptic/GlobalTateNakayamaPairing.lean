import Langlands.Endoscopy.LocalDuality.ExponentialCupProof
import Langlands.Cohomology.Tate.NormZeroCocycleProof
import Batteries.Tactic.OpenPrivate

/-! # Comparing norm-zero tensor classes along an inflation

Let `π : G' → G` be a surjection of finite groups, with compatible maps of coefficient
modules `ι : A → A'` and of lattices `τ : D → D'`. Suppose the inflation of a
two-cocycle `a` of `G` agrees with `m` times a two-cocycle `a'` of `G'`, where
`m * |G| = |G'|` and the class of `a'` has order `|G'|`. If the inflated image of the
norm-zero tensor cocycle of `x ∈ D` is cohomologous to the norm-zero tensor cocycle of
`x' ∈ D'`, then every fixed character of `D'` takes the same value on `x'` and on `τ x`.

The proof pairs both cocycles with an exponential boundary of the character, as in the
evaluation formula for the finite Tate pairing. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GlobalTateNakayama

open CategoryTheory groupCohomology Langlands.Tate Langlands.Endoscopy.LocalDuality
open scoped MonoidalCategory TensorProduct

universe u

/-- Additive maps respect the scalars in the lifted copy of the integers. -/
def integralLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module IntegralScalar.{u} M] [Module IntegralScalar.{u} N] (f : M →+ N) :
    M →ₗ[IntegralScalar.{u}] N where
  toAddHom := f.toAddHom
  map_smul' r m := map_intCast_smul f IntegralScalar.{u} IntegralScalar.{u} r.down m

@[simp]
lemma integralLinear_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module IntegralScalar.{u} M] [Module IntegralScalar.{u} N] (f : M →+ N) (m : M) :
    integralLinear.{u} f m = f m := rfl

open private Langlands.Endoscopy.LocalDuality.periodExp_eq_iff Langlands.Endoscopy.LocalDuality.dualSum_eq from
  Langlands.Endoscopy.LocalDuality.ExponentialCupProof

/-- The exponential `periodExp` identifies two numbers exactly when their difference
is an integer. -/
lemma periodExp_eq_iff (z w : ℂ) :
    periodExp z = periodExp w ↔ ∃ n : ℤ, (n : ℂ) = z - w :=
  Langlands.Endoscopy.LocalDuality.periodExp_eq_iff z w

section Contraction

variable {R G : Type u} [CommRing R] [Group G] (A D : Rep.{u} R G)

lemma contractRight_tmul (f : D →ₗ[R] R) (v : A) (y : D) :
    Tate.contractRight A D f (v ⊗ₜ[R] y) = f y • v := by
  rw [Tate.contractRight, TensorProduct.lift.tmul]
  rfl

lemma tensor_ρ_tmul (g : G) (v : A) (y : D) :
    (A ⊗ D).ρ g (v ⊗ₜ[R] y) = A.ρ g v ⊗ₜ[R] D.ρ g y :=
  TensorProduct.map_tmul (A.ρ g) (D.ρ g) _ _

/-- Contract the dual cocycle identity after acting on the tensor. -/
lemma contractRight_mul (b : G → D →ₗ[R] R) (hb : IsDualCocycle D b) (g h : G)
    (t : A ⊗[R] D) :
    Tate.contractRight A D (b (g * h)) ((A ⊗ D).ρ g t) =
      Tate.contractRight A D (b g) ((A ⊗ D).ρ g t) + A.ρ g (Tate.contractRight A D (b h) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v y =>
    rw [tensor_ρ_tmul, contractRight_tmul, contractRight_tmul, contractRight_tmul, hb,
      D.ρ.inv_self_apply, add_smul, map_smul]
  | add s t hs ht =>
    simp only [map_add, hs, ht]
    abel

lemma evaluationCup_add (b : G → D →ₗ[R] R) (z₁ z₂ : G → A ⊗[R] D) (p : G × G) :
    evaluationCup A D b (z₁ + z₂) p = evaluationCup A D b z₁ p + evaluationCup A D b z₂ p := by
  simp only [evaluationCup, Pi.add_apply, map_add]

/-- The evaluation cup with a principal one-cochain is the differential of the negative
contraction. -/
lemma evaluationCup_principal (b : G → D →ₗ[R] R) (hb : IsDualCocycle D b)
    (w : A ⊗[R] D) (g h : G) :
    evaluationCup A D b (fun k => (A ⊗ D).ρ k w - w) (g, h) =
      d₁₂ A (fun k => -Tate.contractRight A D (b k) ((A ⊗ D).ρ k w)) (g, h) := by
  change Tate.contractRight A D (b g) ((A ⊗ D).ρ g ((A ⊗ D).ρ h w - w)) =
    A.ρ g (-Tate.contractRight A D (b h) ((A ⊗ D).ρ h w)) -
      -Tate.contractRight A D (b (g * h)) ((A ⊗ D).ρ (g * h) w) +
      -Tate.contractRight A D (b g) ((A ⊗ D).ρ g w)
  rw [map_sub, map_sub, map_neg, Rep.ρ_mul, LinearMap.comp_apply,
    contractRight_mul A D b hb]
  abel

end Contraction

section Inflation

variable {R G G' : Type u} [CommRing R] [Group G] [Group G']
  {A D : Rep.{u} R G} {A' D' : Rep.{u} R G'} (π : G' →* G)
  (ι : A →ₗ[R] A') (τ : D →ₗ[R] D')

lemma tensor_map_equivariant (hι : ∀ (g : G') (v : A), ι (A.ρ (π g) v) = A'.ρ g (ι v))
    (hτ : ∀ (g : G') (y : D), τ (D.ρ (π g) y) = D'.ρ g (τ y)) (g : G') (t : A ⊗[R] D) :
    (A' ⊗ D').ρ g (TensorProduct.map ι τ t) = TensorProduct.map ι τ ((A ⊗ D).ρ (π g) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v y =>
    rw [TensorProduct.map_tmul, tensor_ρ_tmul, tensor_ρ_tmul, TensorProduct.map_tmul, hι, hτ]
  | add s t hs ht => simp only [map_add, hs, ht]

lemma contractRight_map (f : D' →ₗ[R] R) (t : A ⊗[R] D) :
    Tate.contractRight A' D' f (TensorProduct.map ι τ t) = ι (Tate.contractRight A D (f ∘ₗ τ) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v y =>
    rw [TensorProduct.map_tmul, contractRight_tmul, contractRight_tmul, map_smul,
      LinearMap.comp_apply]
  | add s t hs ht => simp only [map_add, hs, ht]

lemma evaluationCup_inflate
    (hι : ∀ (g : G') (v : A), ι (A.ρ (π g) v) = A'.ρ g (ι v))
    (hτ : ∀ (g : G') (y : D), τ (D.ρ (π g) y) = D'.ρ g (τ y))
    (b : G → D →ₗ[R] R) (b' : G' → D' →ₗ[R] R) (hb : ∀ g : G', b (π g) = b' g ∘ₗ τ)
    (z : G → A ⊗[R] D) (g h : G') :
    evaluationCup A' D' b' (fun k => TensorProduct.map ι τ (z (π k))) (g, h) =
      ι (evaluationCup A D b z (π g, π h)) := by
  change Tate.contractRight A' D' (b' g) ((A' ⊗ D').ρ g (TensorProduct.map ι τ (z (π h)))) =
    ι (Tate.contractRight A D (b (π g)) ((A ⊗ D).ρ (π g) (z (π h))))
  rw [tensor_map_equivariant π ι τ hι hτ, contractRight_map, hb]

end Inflation

section Boundary

variable {G G' : Type u} [Group G] [Group G']
  {D : Rep.{u} IntegralScalar.{u} G} {D' : Rep.{u} IntegralScalar.{u} G'}
  (π : G' →* G) (hπ : Function.Surjective π) (τ : D →ₗ[IntegralScalar.{u}] D')

/-- A dual cochain on the quotient group, obtained from a dual cochain on the larger
group by composing with `τ` at a chosen preimage of each element. -/
def pulledBoundary (b' : G' → D' →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (h : G) :
    D →ₗ[IntegralScalar.{u}] IntegralScalar.{u} :=
  b' (Function.surjInv hπ h) ∘ₗ τ

variable {π τ}

lemma pulledBoundary_down (hτ : ∀ (g : G') (y : D), τ (D.ρ (π g) y) = D'.ρ g (τ y))
    (b' : G' → D' →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (L : D' →+ ℂ)
    (hbL : ∀ (g : G') (y : D'), ((b' g y).down : ℂ) = L (D'.ρ g⁻¹ y) - L y) (h : G) (x : D) :
    ((pulledBoundary π hπ τ b' h x).down : ℂ) = L (τ (D.ρ h⁻¹ x)) - L (τ x) := by
  have h0 : π (Function.surjInv hπ h) = h := Function.surjInv_eq hπ h
  change ((b' (Function.surjInv hπ h) (τ x)).down : ℂ) = _
  rw [hbL, ← hτ, map_inv π, h0]

lemma pulledBoundary_comp (hτ : ∀ (g : G') (y : D), τ (D.ρ (π g) y) = D'.ρ g (τ y))
    (b' : G' → D' →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (L : D' →+ ℂ)
    (hbL : ∀ (g : G') (y : D'), ((b' g y).down : ℂ) = L (D'.ρ g⁻¹ y) - L y) (g : G') :
    pulledBoundary π hπ τ b' (π g) = b' g ∘ₗ τ := by
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply Int.cast_injective (α := ℂ)
  rw [pulledBoundary_down hπ hτ b' L hbL, LinearMap.comp_apply, hbL, ← hτ, map_inv π]

lemma pulledBoundary_isDualCocycle
    (hτ : ∀ (g : G') (y : D), τ (D.ρ (π g) y) = D'.ρ g (τ y))
    (b' : G' → D' →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (hb' : IsDualCocycle D' b')
    (L : D' →+ ℂ)
    (hbL : ∀ (g : G') (y : D'), ((b' g y).down : ℂ) = L (D'.ρ g⁻¹ y) - L y) :
    IsDualCocycle D (pulledBoundary π hπ τ b') := by
  intro h₁ h₂ x
  obtain ⟨g₁, rfl⟩ := hπ h₁
  obtain ⟨g₂, rfl⟩ := hπ h₂
  rw [← map_mul, pulledBoundary_comp hπ hτ b' L hbL, pulledBoundary_comp hπ hτ b' L hbL,
    pulledBoundary_comp hπ hτ b' L hbL, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hb', ← hτ, map_inv π]

end Boundary

variable {G : Type u} [Group G] [Fintype G] (D : Rep.{u} IntegralScalar.{u} G)

/-- The inverse action reindexes the norm, so `dualSum` of a norm-zero vector is the
order of the group times the logarithm. -/
lemma dualSum_eq (b : G → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (L : D →+ ℂ)
    (hb : ∀ (g : G) (x : D), ((b g x).down : ℂ) = L (D.ρ g⁻¹ x) - L x)
    (x : D) (hx : (∑ g : G, D.ρ g x) = 0) :
    ((dualSum D b x).down : ℂ) = (Fintype.card G : ℂ) * L x :=
  Langlands.Endoscopy.LocalDuality.dualSum_eq D b L hb x hx

variable {G' : Type u} [Group G'] [Fintype G']
  {A : Rep.{u} IntegralScalar.{u} G} {A' D' : Rep.{u} IntegralScalar.{u} G'}

/-- Inflation compares norm-zero tensor classes. Suppose `π : G' → G` is surjective,
`ι` and `τ` are compatible with `π`, the inflation of `ι ∘ a` is cohomologous to `m • a'`
with `m * |G| = |G'|`, and the class of `a'` has order `|G'|`. If the inflated image of
the norm-zero tensor cocycle of `x` is cohomologous to that of `x'`, then every fixed
character of `D'` takes the same value at `x'` and at `τ x`. -/
theorem character_eq_of_inflation
    [Module.Free IntegralScalar.{u} D'] [Module.Finite IntegralScalar.{u} D']
    (π : G' →* G) (hπ : Function.Surjective π)
    (ι : A →ₗ[IntegralScalar.{u}] A') (hι : ∀ (g : G') (v : A), ι (A.ρ (π g) v) = A'.ρ g (ι v))
    (τ : D →ₗ[IntegralScalar.{u}] D') (hτ : ∀ (g : G') (y : D), τ (D.ρ (π g) y) = D'.ρ g (τ y))
    (a : cocycles₂ A) (a' : cocycles₂ A') (m : ℕ)
    (hinf : ∃ β : G' → A', ∀ σ ρ : G',
      ι (a (π σ, π ρ)) + β (σ * ρ) = β σ + A'.ρ σ (β ρ) + m • a' (σ, ρ))
    (hord : addOrderOf (H2π A' a') = Fintype.card G')
    (hcard : m * Fintype.card G = Fintype.card G')
    (x : D) (hx : (∑ h : G, D.ρ h x) = 0) (x' : D') (hx' : (∑ g : G', D'.ρ g x') = 0)
    (hcoh : ∃ w : A' ⊗[IntegralScalar.{u}] D', ∀ g : G',
      normZeroCochain A' D' a' x' g =
        TensorProduct.map ι τ (normZeroCochain A D a x (π g)) + ((A' ⊗ D').ρ g w - w))
    (κ : fixedDual (integralAction D')) :
    κ.val (Multiplicative.ofAdd x') = κ.val (Multiplicative.ofAdd (τ x)) := by
  obtain ⟨b', hb', L, hL, hbL⟩ := (exponentialCup.{u} normZeroCocycle G' A' D' κ).1
  set bE := pulledBoundary π hπ τ b' with hbE_def
  have hbE : IsDualCocycle D bE := pulledBoundary_isDualCocycle hπ hτ b' hb' L hbL
  have hbEcomp : ∀ g : G', bE (π g) = b' g ∘ₗ τ := pulledBoundary_comp hπ hτ b' L hbL
  obtain ⟨c, hc, hcH⟩ := (normZeroCocycle A D a x hx).2 bE hbE
  obtain ⟨c', hc', hc'H⟩ := (normZeroCocycle A' D' a' x' hx').2 b' hb'
  obtain ⟨β, hβ⟩ := hinf
  obtain ⟨w, hw⟩ := hcoh
  set s := (dualSum D bE x).down with hs_def
  set s' := (dualSum D' b' x').down with hs'_def
  have hcH' : H2π A c = s • H2π A a :=
    hcH.trans (Int.cast_smul_eq_zsmul IntegralScalar.{u} s (H2π A a))
  have hc'H' : H2π A' c' = s' • H2π A' a' :=
    hc'H.trans (Int.cast_smul_eq_zsmul IntegralScalar.{u} s' (H2π A' a'))
  -- the class of `c` is `s` times the class of `a`
  obtain ⟨e, he⟩ : ⇑c - ⇑(s • a) ∈ coboundaries₂ A :=
    (H2π_eq_iff c (s • a)).mp (by rw [hcH', map_zsmul])
  have hcpt : ∀ h₁ h₂ : G, c (h₁, h₂) = s • a (h₁, h₂) + d₁₂ A e (h₁, h₂) := by
    intro h₁ h₂
    have := congrFun he (h₁, h₂)
    change d₁₂ A e (h₁, h₂) = c (h₁, h₂) - s • a (h₁, h₂) at this
    rw [this]
    abel
  -- the pointwise form of the evaluated cocycle on `G'`
  have hc'pt : ∀ g₁ g₂ : G', c' (g₁, g₂) = ι (c (π g₁, π g₂)) +
      d₁₂ A' (fun k => -Tate.contractRight A' D' (b' k) ((A' ⊗ D').ρ k w)) (g₁, g₂) := by
    intro g₁ g₂
    have hz : normZeroCochain A' D' a' x' =
        (fun k => TensorProduct.map ι τ (normZeroCochain A D a x (π k))) +
          (fun k : G' => ((A' ⊗ D').ρ k w - w : A' ⊗[IntegralScalar.{u}] D')) := funext hw
    change c'.val (g₁, g₂) = _
    rw [hc', hz, evaluationCup_add, evaluationCup_inflate π ι τ hι hτ bE b' hbEcomp,
      evaluationCup_principal A' D' b' hb', ← hc]
    rfl
  have hιa : ∀ g₁ g₂ : G', ι (a (π g₁, π g₂)) =
      d₁₂ A' β (g₁, g₂) + m • a' (g₁, g₂) := by
    intro g₁ g₂
    change _ = A'.ρ g₁ (β g₂) - β (g₁ * g₂) + β g₁ + _
    rw [← add_right_cancel_iff (a := β (g₁ * g₂)), hβ]
    abel
  have hιd : ∀ g₁ g₂ : G', ι (d₁₂ A e (π g₁, π g₂)) =
      d₁₂ A' (fun k => ι (e (π k))) (g₁, g₂) := by
    intro g₁ g₂
    change ι (A.ρ (π g₁) (e (π g₂)) - e (π g₁ * π g₂) + e (π g₁)) =
      A'.ρ g₁ (ι (e (π g₂))) - ι (e (π (g₁ * g₂))) + ι (e (π g₁))
    rw [map_add, map_sub, hι, map_mul]
  -- the class of `c'` is `s * m` times the class of `a'`
  have key : H2π A' c' = H2π A' ((s * (m : ℤ)) • a') := by
    apply (H2π_eq_iff _ _).mpr
    refine ⟨s • β + (fun k => ι (e (π k))) +
      (fun k => -Tate.contractRight A' D' (b' k) ((A' ⊗ D').ρ k w)), ?_⟩
    funext ⟨g₁, g₂⟩
    change d₁₂ A' (s • β + (fun k => ι (e (π k))) +
      (fun k => -Tate.contractRight A' D' (b' k) ((A' ⊗ D').ρ k w))) (g₁, g₂) =
        c' (g₁, g₂) - (s * (m : ℤ)) • a' (g₁, g₂)
    rw [map_add, map_add, map_zsmul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, hc'pt, hcpt,
      map_add, map_zsmul, hιa, hιd, mul_smul, natCast_zsmul, smul_add]
    abel
  -- hence `|G'|` divides `s' - s * m`
  have hzero : (s' - s * (m : ℤ)) • H2π A' a' = 0 := by
    rw [sub_smul, ← hc'H', key, map_zsmul, sub_self]
  have hdvd : (Fintype.card G' : ℤ) ∣ s' - s * (m : ℤ) := by
    rw [← hord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hzero
  obtain ⟨k, hk⟩ := hdvd
  -- evaluate both sums through the logarithm
  have hs' : ((s' : ℤ) : ℂ) = (Fintype.card G' : ℂ) * L x' := dualSum_eq D' b' L hbL x' hx'
  have hs : ((s : ℤ) : ℂ) = (Fintype.card G : ℂ) * L (τ x) := by
    have := dualSum_eq D bE (L.comp τ.toAddMonoidHom)
      (fun h y => pulledBoundary_down hπ hτ b' L hbL h y) x hx
    simpa using this
  have hkC : ((k : ℤ) : ℂ) = L x' - L (τ x) := by
    have hcardC : (m : ℂ) * (Fintype.card G : ℂ) = (Fintype.card G' : ℂ) := by
      exact_mod_cast hcard
    have hG' : (Fintype.card G' : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hkz : ((s' - s * (m : ℤ) : ℤ) : ℂ) = (Fintype.card G' : ℂ) * k := by
      exact_mod_cast hk
    rw [Int.cast_sub, Int.cast_mul, hs', hs, Int.cast_natCast] at hkz
    apply mul_left_cancel₀ hG'
    rw [← hkz, ← hcardC]
    ring
  apply Units.ext
  rw [← hL, ← hL]
  exact (periodExp_eq_iff _ _).mpr ⟨k, hkC⟩

end Langlands.Stabilization.Elliptic.GlobalTateNakayama
