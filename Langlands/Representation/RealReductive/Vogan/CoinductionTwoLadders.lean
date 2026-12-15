import Langlands.Representation.RealReductive.Vogan.CoinductionZeroCounit
import Langlands.Representation.RealReductive.Vogan.LocallyFiniteCoordinates
import Langlands.Representation.Archimedean.HarishChandraPairOneParameter

/-! # Irreducibility from two reflected strings of compact weights -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Langlands.Archimedean.HarishChandraPair
open Langlands.Automorphic
open private isGKModule_restrict from Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof
open private action_mem_of_tangent from Langlands.Representation.Archimedean.HarishChandraPairOneParameter
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v u' v' w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {i : P.RelativePairHom Q} {W : ModuleRep.{u,v,w} P} {X : ModuleRep.{u',v',w} Q}
  {c : X.Space →ₗ[ℂ] W.Space}

/-- The counit of a right adjoint value detects every nonzero submodule. -/
theorem ModuleRep.IsRightAdjointValue.detects (hc : ModuleRep.IsRightAdjointValue i W X c)
    (U : Submodule ℂ X.Space) (hU : PlaceComponent.IsStable X.groupAction X.lieAction U)
    (hz : ∀ x ∈ U, c x = 0) : U = ⊥ := by
  let Y : ModuleRep.{u',v',w} Q := {
    Space := U
    groupAction := PlaceComponent.restrictCompact hU
    lieAction := PlaceComponent.restrictLie hU
    isGKModule := isGKModule_restrict Q hU X.isGKModule }
  have hi : Y.Intertwines X U.subtype := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have h := hc.2.2.2 Y 0 (by simp) (by simp)
  have h0 : U.subtype = 0 := h.unique ⟨hi,LinearMap.ext fun x => hz _ x.prop⟩
    ⟨Y.intertwines_zero X, by simp⟩
  exact bot_unique fun x hx => LinearMap.congr_fun h0 ⟨x,hx⟩

namespace TwoLadders
variable (X) (H E F Z : L') (m : ℕ) (z : ℂ) (f : X.Space →ₗ[ℂ] ℂ)
local notation "π" => X.lieAction
local notation "ρ" => X.groupAction

private def coeff (n : ℕ) := f.comp (π F ^ n)

private theorem step (n : ℕ) (x : X.Space) :
    coeff X F f (n+1) x = coeff X F f n (π F x) := by
  simp only [coeff,pow_succ,LinearMap.comp_apply,Module.End.mul_apply]

private theorem weight (hh : ⁅F,H⁆ = (2 : ℂ) • F) (hf : ∀ x, f (π H x) = m * f x)
    (n : ℕ) (x : X.Space) : coeff X F f n (π H x) = (m + 2 * (n : ℂ)) * coeff X F f n x := by
  have h (y) : π F (π H y) = π H (π F y) + (2 : ℂ) • π F y := by
    apply sub_eq_iff_eq_add'.mp
    change ⁅π F,π H⁆ y = _
    rw [← LieHom.map_lie,hh,map_smul]; rfl
  induction n generalizing x with
  | zero => simpa [coeff] using hf x
  | succ n ih => rw [step,h,map_add,map_smul,ih,step,smul_eq_mul,Nat.cast_succ]; ring

private theorem raise (hh : ⁅F,H⁆ = (2 : ℂ) • F) (he : ⁅F,E⁆ = -H)
    (hf : ∀ x, f (π H x) = m * f x) (hg : ∀ x, f (π E x) = 0)
    (n : ℕ) (x : X.Space) :
    coeff X F f (n+1) (π E x) = -((n : ℂ)+1) * (m + (n : ℂ)) * coeff X F f n x := by
  have h (y) : π F (π E y) = π E (π F y) - π H y := by
    rw [sub_eq_add_neg]
    apply sub_eq_iff_eq_add'.mp
    change ⁅π F,π E⁆ y = _
    rw [← LieHom.map_lie,he,map_neg]; rfl
  induction n generalizing x with
  | zero => rw [step,h]; simp [coeff,hf,hg]
  | succ n ih =>
    rw [step,h,map_sub,ih,weight X H F m f hh hf,step,Nat.cast_succ]
    ring

private theorem center (hz : ⁅F,Z⁆ = 0) (hf : ∀ x, f (π Z x) = z * f x)
    (n : ℕ) (x : X.Space) : coeff X F f n (π Z x) = z * coeff X F f n x := by
  have h (y) : π F (π Z y) = π Z (π F y) := by
    apply sub_eq_zero.mp
    change ⁅π F,π Z⁆ y = _
    rw [← LieHom.map_lie,hz,map_zero]; rfl
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => rw [step,h,ih,step]

private theorem locally_finite (hQ : Q.IsCompatible) (hh : H ∈ Q.kAlgebra) (x : X.Space) :
    ∃ D : Submodule ℂ X.Space, FiniteDimensional ℂ D ∧ x ∈ D ∧ ∀ y ∈ D, π H y ∈ D := by
  let D := FiniteVectors.orbitSubrepresentation ρ x
  refine ⟨D.toSubmodule,X.isGKModule.1 x,FiniteVectors.self_mem_orbitSpan ρ x,fun y hy => ?_⟩
  have h := hQ.kAlgebra_le_span_tangent H hh
  clear hh
  induction h using Submodule.span_induction with
  | mem A ha => obtain ⟨γ,hγ⟩ := ha; exact action_mem_of_tangent hγ X.isGKModule D hy
  | zero => simp
  | add A B _ _ ha hb => rw [map_add,LinearMap.add_apply]; exact D.toSubmodule.add_mem ha hb
  | smul a A _ ha => rw [map_smul,LinearMap.smul_apply]; exact D.toSubmodule.smul_mem a ha

private def wt (p : Bool × ℕ) : ℂ :=
  if p.1 then -(m + 2 * (p.2 : ℂ)) else m + 2 * (p.2 : ℂ)

private theorem distinct (hm : 0 < m) : Function.Injective (wt m) := by
  rintro ⟨b,n⟩ ⟨d,l⟩ h
  cases b <;> cases d <;> simp [wt] at h ⊢ <;>
    first | exact_mod_cast h | (have h' := congrArg Complex.re h; simp at h'; linarith [show (0 : ℝ) < m by exact_mod_cast hm, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) l])

variable (i W c) (b : W.Space ≃ₗ[ℂ] ℂ) (s : K')
local notation "a" => (b.toLinearMap.comp c)
local notation "u" => coeff X F a

/-- A coinduced module with a one-dimensional coefficient and two compact
cosets is simple when nonzero, under the indicated rank-one relations. -/
def Simple : Prop :=
  Q.IsCompatible → H ∈ Q.kAlgebra → 0 < m →
  ⁅F,H⁆ = (2 : ℂ) • F → ⁅F,E⁆ = -H → ⁅F,Z⁆ = 0 →
  (∀ A : L', ∃ p q r t : ℂ, A = p • H + q • E + r • F + t • Z) →
  Q.ad s H = -H → (∀ k : K', ∃ g, k = i.groupHom g ∨ k = i.groupHom g * s) →
  (∀ g, ∃ r : ℂ, Q.ad (i.groupHom g) F = r • F) →
  ModuleRep.IsRightAdjointValue i W X c →
  (∀ x, a (π H x) = m * a x) → (∀ x, a (π E x) = 0) → (∀ x, a (π Z x) = z * a x) →
  Nontrivial X.Space → IsIrreducibleGKModule ρ π

theorem simple : Simple i W X c H E F Z m z b s := by
  intro hQ hH hm hh he hz hspan hs hcos hroot hc hf hg hcen hX
  let φ : Bool × ℕ → X.Space →ₗ[ℂ] ℂ := fun p =>
    if p.1 then (u p.2).comp (ρ s) else u p.2
  have hw := weight X H F m a hh hf
  have hu := raise X H E F m a hh he hf hg
  have hφ (p) (x) : φ p (π H x) = wt m p * φ p x := by
    rcases p with ⟨_|_,n⟩
    · exact hw n x
    · change u n (ρ s (π H x)) = -(m + 2 * (n : ℂ)) * u n (ρ s x)
      rw [X.isGKModule.2.2.2,hs,map_neg,LinearMap.neg_apply,map_neg,hw,neg_mul]
  let D : Submodule ℂ X.Space := ⨅ (k : K') (n : ℕ), LinearMap.ker ((u n).comp (ρ k))
  have hd (x) : x ∈ D ↔ ∀ k n, u n (ρ k x) = 0 := by
    simp only [D,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]
  have hd0 : D = ⊥ := by
    apply hc.detects
    · constructor
      · intro g x hx
        rw [hd]
        intro k n
        rw [← Module.End.mul_apply,← map_mul]
        exact (hd x).mp hx _ n
      · intro A x hx
        rw [hd]
        intro k n
        have hx' := (hd x).mp hx k
        rw [X.isGKModule.2.2.2]
        obtain ⟨p,q,r,t,h⟩ := hspan (Q.ad k A)
        have hE : u n (π E (ρ k x)) = 0 := by
          cases n with
          | zero => exact hg _
          | succ n => rw [hu,hx',mul_zero]
        have hF : u n (π F (ρ k x)) = 0 := by rw [← step,hx']
        rw [h]
        simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hw,hE,hF,
          center X F Z z a hz hcen,hx',mul_zero,smul_zero,add_zero]
    · intro x hx
      apply b.injective
      have h := (hd x).mp hx 1 0
      simpa [coeff] using h
  have sep (x) (hx : ∀ p, φ p x = 0) : x = 0 := by
    suffices h : x ∈ D by rwa [hd0,Submodule.mem_bot] at h
    rw [hd]
    have hshift (g) (y) (hy : ∀ n, u n y = 0) : ∀ n, u n (ρ (i.groupHom g) y) = 0 := by
      obtain ⟨r,hr⟩ := hroot g⁻¹
      have heq (v) : π F (ρ (i.groupHom g) v) = r • ρ (i.groupHom g) (π F v) := by
        have h := X.isGKModule.2.2.2 (i.groupHom g⁻¹) F (ρ (i.groupHom g) v)
        rw [hr,map_smul,LinearMap.smul_apply,← Module.End.mul_apply (ρ (i.groupHom g⁻¹)) (ρ (i.groupHom g)),← map_mul,← map_mul,
          inv_mul_cancel,map_one,map_one,Module.End.one_apply] at h
        apply_fun (ρ (i.groupHom g)) at h
        rwa [← Module.End.mul_apply,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,
          Module.End.one_apply,map_smul] at h
      intro n
      induction n generalizing y with
      | zero =>
        have hy0 : c y = 0 := b.injective (by simpa [coeff] using hy 0)
        change b (c (ρ (i.groupHom g) y)) = 0
        rw [hc.2.1,hy0,map_zero,map_zero]
      | succ n ih =>
        rw [step,heq,map_smul,ih (π F y) (fun l => by rw [← step,hy]),smul_zero]
    intro k n
    obtain ⟨g,rfl|rfl⟩ := hcos k
    · exact hshift g x (fun j => hx (false,j)) n
    · rw [map_mul,Module.End.mul_apply]
      exact hshift g (ρ s x) (fun j => hx (true,j)) n
  refine ⟨hX,fun U hK hL => ?_⟩
  by_cases h0 : ∀ x ∈ U, c x = 0
  · exact Or.inl (hc.detects U ⟨hK,hL⟩ h0)
  push Not at h0
  obtain ⟨x,hx,hn⟩ := h0
  have hit (n : ℕ) : ∃ y ∈ U, u n y ≠ 0 := by
    induction n with
    | zero => exact ⟨x,hx,show b (c x) ≠ 0 from (map_ne_zero_iff b b.injective).mpr hn⟩
    | succ n ih =>
      obtain ⟨y,hy,hy'⟩ := ih
      refine ⟨π E y,hL E y hy,?_⟩
      rw [hu]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n))
        (by exact_mod_cast (Nat.add_pos_left hm n).ne')) hy'
  right
  apply locallyFiniteCoordinates (π H) φ (wt m) U (distinct m hm) hφ
    (locally_finite X H hQ hH) sep (hL H)
  rintro ⟨_|_,n⟩
  · exact hit n
  · obtain ⟨y,hy,hn'⟩ := hit n
    refine ⟨ρ s⁻¹ y,hK _ y hy,?_⟩
    change u n (ρ s (ρ s⁻¹ y)) ≠ 0
    rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

#check Simple
end TwoLadders
end Langlands.Archimedean.HarishChandraPair
