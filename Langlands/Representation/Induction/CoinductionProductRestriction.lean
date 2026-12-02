import Langlands.Representation.Induction.Definitions

/-! # Restriction of covariant functions along a subgroup factorization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Induction

open Representation

variable {R G W : Type*} [CommRing R] [Group G] [AddCommGroup W] [Module R W]
  (K N : Subgroup G) (σ : Representation R K W)

local notation "σN" => σ.comp (N.subtype.subgroupComap K)
local notation "H" => K.comap N.subtype

/-- Restrict a covariant function to a subgroup, imposing the covariance of the intersection. -/
def coindRestriction : coindV K.subtype σ →ₗ[R] coindV (K.comap N.subtype).subtype σN where
  toFun f := ⟨fun n => f.1 (n : G), fun k n => f.2 (N.subtype.subgroupComap K k) (n : G)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coindFactorValue_eq (f : coindV (K.comap N.subtype).subtype σN)
    {k k' : K} {n n' : N} (he : (k : G) * (n : G) = (k' : G) * (n' : G)) :
    σ k (f.1 n) = σ k' (f.1 n') := by
  have h : ((k⁻¹ * k' : K) : G) = ((n * n'⁻¹ : N) : G) := by
    change (k : G)⁻¹ * (k' : G) = (n : G) * (n' : G)⁻¹
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← he, inv_mul_cancel_left]
  let u : H := ⟨n * n'⁻¹, by
    change ((n * n'⁻¹ : N) : G) ∈ K
    rw [← h]
    exact (k⁻¹ * k' : K).property⟩
  have hu : N.subtype.subgroupComap K u = k⁻¹ * k' := Subtype.ext h.symm
  have hf := f.2 u n'
  change f.1 ((n * n'⁻¹) * n') = σ (N.subtype.subgroupComap K u) (f.1 n') at hf
  rw [inv_mul_cancel_right, hu] at hf
  rw [hf, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

private theorem coindRestriction_bijective
    (hprod : ∀ g : G, ∃ k : K, ∃ n : N, g = (k : G) * (n : G)) :
    Function.Bijective (coindRestriction K N σ) := by
  constructor
  · intro f f' he
    apply Subtype.ext
    funext g
    obtain ⟨k, n, rfl⟩ := hprod g
    change f.1 (K.subtype k * (n : G)) = f'.1 (K.subtype k * (n : G))
    rw [f.2 k (n : G), f'.2 k (n : G)]
    exact congrArg (σ k) (congrArg (fun u : coindV (K.comap N.subtype).subtype σN => u.1 n) he)
  · intro f
    choose k n hkn using hprod
    let F : G → W := fun x => σ (k x) (f.1 (n x))
    have heval (a : K) (b : N) : F ((a : G) * (b : G)) = σ a (f.1 b) :=
      coindFactorValue_eq K N σ f (hkn ((a : G) * (b : G))).symm
    let F' : coindV K.subtype σ := ⟨F, fun a x => by
      calc F ((a : G) * x) = F (((a * k x : K) : G) * (n x : G)) := by
            change F ((a : G) * x) = F (((a : G) * (k x : G)) * (n x : G))
            rw [mul_assoc, ← hkn x]
        _ = σ a (F x) := by
          rw [heval, map_mul, Module.End.mul_apply]⟩
    refine ⟨F', Subtype.ext (funext fun b => ?_)⟩
    change F (b : G) = f.1 b
    simpa only [OneMemClass.coe_one, one_mul, map_one, Module.End.one_apply] using heval 1 b

/-- When `G = K N`, restriction identifies the two covariant function spaces
as representations of `N`. -/
def coindProductEquiv (hprod : ∀ g : G, ∃ k : K, ∃ n : N, g = (k : G) * (n : G)) :
    Representation.Equiv ((coind K.subtype σ).comp N.subtype)
      (coind (K.comap N.subtype).subtype σN) :=
  Representation.Equiv.mk (LinearEquiv.ofBijective (coindRestriction K N σ)
    (coindRestriction_bijective K N σ hprod)) (fun _ => rfl)

variable (hprod : ∀ g : G, ∃ k : K, ∃ n : N, g = (k : G) * (n : G))

@[simp] theorem coindProductEquiv_apply (f : coindV K.subtype σ) (n : N) :
    (coindProductEquiv K N σ hprod f).1 n = f.1 (n : G) := rfl

/-- The extension of a restricted covariant function has the expected value at every product. -/
theorem coindProductEquiv_symm_apply_mul (f : coindV (K.comap N.subtype).subtype σN) (k : K) (n : N) :
    ((coindProductEquiv K N σ hprod).symm f).1 ((k : G) * (n : G)) = σ k (f.1 n) := by
  let e := coindProductEquiv K N σ hprod
  change (e.symm f).1 (K.subtype k * (n : G)) = _
  rw [(e.symm f).2 k (n : G)]
  exact congrArg (σ k) (congrArg (fun u : coindV (K.comap N.subtype).subtype σN => u.1 n) (e.apply_symm_apply f))

/-- A factorization of `n * g` gives the formula for the transported translation by `g`. -/
theorem coindProductEquiv_translate (f : coindV (K.comap N.subtype).subtype σN) (n : N) (g : G) (k : K) (m : N)
    (he : (n : G) * g = (k : G) * (m : G)) :
    (coindProductEquiv K N σ hprod
      (coind K.subtype σ g ((coindProductEquiv K N σ hprod).symm f))).1 n = σ k (f.1 m) := by
  change ((coindProductEquiv K N σ hprod).symm f).1 ((n : G) * g) = _
  rw [he, coindProductEquiv_symm_apply_mul]

/-- If multiplication is a quotient map and the coefficient action is continuous,
continuity of a covariant function on `N` implies continuity of its extension. -/
theorem continuous_coindProductEquiv_symm [TopologicalSpace G] [TopologicalSpace W]
    (hquot : Topology.IsQuotientMap (fun x : K × N => (x.1 : G) * (x.2 : G)))
    (hσ : Continuous (fun x : K × W => σ x.1 x.2)) (f : coindV (K.comap N.subtype).subtype σN)
    (hf : Continuous f.1) : Continuous ((coindProductEquiv K N σ hprod).symm f).1 := by
  apply hquot.continuous_iff.mpr
  refine (hσ.comp (continuous_fst.prodMk (hf.comp continuous_snd))).congr ?_
  intro x
  exact (coindProductEquiv_symm_apply_mul K N σ hprod f x.1 x.2).symm

end Langlands.Induction
