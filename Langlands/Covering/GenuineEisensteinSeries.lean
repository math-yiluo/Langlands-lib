import Langlands.Covering.GenuineAutomorphicForms
import Langlands.Covering.GenuineConstantTerms
import Langlands.Global.AdelicBlockDeterminantCharacter
import Langlands.Group.GL.SingletonBlocks
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices

/-!
# Eisenstein series on covers of the adelic general linear group

For a group homomorphism `p : E →* GL_r(𝔸_K)` and a homomorphism `s : GL_r(K) →* E`, this
module defines the sum `∑_{γ ∈ P(K) \ GL_r(K)} f(s(γ) g)` over the rational cosets of a standard
block parabolic subgroup `P`, the preimage in `E` of the adelic standard Borel subgroup, the
square root of its modulus character, and the functions on `E` induced from a character of a
subgroup of that preimage, and the functions left invariant under the image of the rational
diagonal torus. It proves that the terms of the sum do not depend on the coset
representatives when `f` is left invariant under `s(P(K))`, and that the sum is then left
invariant under `s(GL_r(K))`.
-/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global NumberField
open Langlands.Global.AdelicBlockDeterminantCharacter

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]

section Series

variable (s : RationalGL K r →* E) (B : BlockShape r)

/-- The rational cosets `P(K) γ` of the standard block parabolic subgroup `P` of shape `B` in
`GL_r(K)`: the quotient by `QuotientGroup.rightRel`. -/
abbrev RationalParabolicCosets (K : Type u) [Field K] {r : ℕ} (B : BlockShape r) :=
  Quotient (QuotientGroup.rightRel (B.parabolic K))

/-- The Eisenstein sum `∑_{γ ∈ P(K) \ GL_r(K)} f(s(γ) g)`, with the representative of each coset
chosen by `Quotient.out`. It is Mathlib's unconditional sum `tsum`: its value where the terms are
summable, which in `ℂ` is absolute convergence, and `0` otherwise. -/
def genuineEisensteinSeries (f : E → ℂ) (g : E) : ℂ :=
  ∑' c : RationalParabolicCosets K B, f (s (Quotient.out c) * g)

variable {s B}

omit [NumberField K] in
/-- When `f` is left invariant under `s(P(K))`, the term of a coset does not depend on the
chosen representative. -/
theorem genuineEisensteinSeries_term_eq {f : E → ℂ}
    (hf : ∀ γ ∈ B.parabolic K, ∀ e, f (s γ * e) = f e) (γ : RationalGL K r) (g : E) :
    f (s (Quotient.out (Quotient.mk (QuotientGroup.rightRel (B.parabolic K)) γ)) * g) =
      f (s γ * g) := by
  have h : γ * (Quotient.out (Quotient.mk (QuotientGroup.rightRel (B.parabolic K)) γ))⁻¹ ∈
      B.parabolic K :=
    QuotientGroup.rightRel_apply.mp (Quotient.mk_out (s := QuotientGroup.rightRel _) γ)
  set δ := Quotient.out (Quotient.mk (QuotientGroup.rightRel (B.parabolic K)) γ)
  have hγ : s γ * g = s (γ * δ⁻¹) * (s δ * g) := by
    rw [map_mul, map_inv]
    group
  rw [hγ, hf _ h]

/-- Right multiplication by `γ` on the rational cosets `P(K) \ GL_r(K)`. -/
def rationalParabolicCosetsMulRight (γ : RationalGL K r) :
    RationalParabolicCosets K B ≃ RationalParabolicCosets K B where
  toFun := Quotient.map' (· * γ) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using h
  invFun := Quotient.map' (· * γ⁻¹) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using h
  left_inv c := by
    induction c using Quotient.inductionOn' with
    | h a => simp only [Quotient.map'_mk'', mul_inv_cancel_right]
  right_inv c := by
    induction c using Quotient.inductionOn' with
    | h a => simp only [Quotient.map'_mk'', inv_mul_cancel_right]

omit [NumberField K] in
/-- When `f` is left invariant under `s(P(K))`, the Eisenstein sum is left invariant under
`s(GL_r(K))`: right multiplication by `γ` permutes the cosets, and `tsum` is invariant under
reindexing by an equivalence, whether or not the terms are summable. -/
theorem genuineEisensteinSeries_rational_mul {f : E → ℂ}
    (hf : ∀ γ ∈ B.parabolic K, ∀ e, f (s γ * e) = f e) (γ : RationalGL K r) (g : E) :
    genuineEisensteinSeries s B f (s γ * g) = genuineEisensteinSeries s B f g := by
  unfold genuineEisensteinSeries
  conv_rhs => rw [← (rationalParabolicCosetsMulRight (K := K) (B := B) γ).tsum_eq]
  refine tsum_congr fun c => ?_
  induction c using Quotient.inductionOn' with
  | h a =>
    change f (s (Quotient.out (Quotient.mk (QuotientGroup.rightRel (B.parabolic K)) a)) *
        (s γ * g)) =
      f (s (Quotient.out (Quotient.mk (QuotientGroup.rightRel (B.parabolic K)) (a * γ))) * g)
    rw [genuineEisensteinSeries_term_eq hf, genuineEisensteinSeries_term_eq hf, map_mul,
      mul_assoc]

end Series

section Borel

variable (p : E →* AdelicGL K r)

/-- The preimage in `E` of the standard Borel subgroup of `GL_r(𝔸_K)`, the upper block parabolic
subgroup of the shape with blocks of size one. -/
def borelPreimage : Subgroup E :=
  ((BlockShape.singletons r).parabolic (AdeleRing (𝓞 K) K)).comap p

/-- The square root `δ_B^{1/2}(p(e))` of the modulus character of the adelic standard Borel
subgroup at the image of an element `e` of its preimage, as a complex unit: the pullback through
`p` of `parabolicHalfCharacter` of `Langlands.Global.AdelicBlockDeterminantCharacter` for the
shape with blocks of size one, whose square at an upper triangular matrix with diagonal `t` is
`∏_{i<j} |t_i / t_j|`. -/
def borelHalfModulus : borelPreimage p →* ℂˣ :=
  (parabolicHalfCharacter K (BlockShape.singletons r)).toMonoidHom.comp (p.subgroupComap _)

end Borel

section Induced

variable [TopologicalSpace E] (p : E →* AdelicGL K r) {s : RationalGL K r →* E}

/-- The left transformation law of a function induced from a character `χ` of a subgroup `M` of
the preimage of the Borel subgroup: `f(m e) = χ(m) δ_B^{1/2}(p(m)) f(e)` for `m ∈ M`, and `f` is
left invariant under the lifts, given by the lift family `U`, of the adelic unipotent radicals of
all standard maximal block parabolic subgroups. These radicals generate the adelic unipotent
radical `N(𝔸_K)` of the Borel subgroup. -/
def IsBorelInducedLaw (U : UnipotentLiftFamily p s) (M : Subgroup E) (hM : M ≤ borelPreimage p)
    (χ : M →* ℂˣ) (f : E → ℂ) : Prop :=
  (∀ (m : M) (e : E), f (m * e) = (χ m : ℂ) * (borelHalfModulus p ⟨m, hM m.2⟩ : ℂ) * f e) ∧
    ∀ {a b : ℕ} (h : a + b = r) (x : AdelicBlockUnipotent K a b) (e : E),
      f (U.lift h x * e) = f e

/-- The smooth functions induced from `χ`: continuous, smooth in the archimedean directions,
of finite level, and satisfying the left transformation law `IsBorelInducedLaw`. -/
def borelInducedFunctions (U : UnipotentLiftFamily p s) (M : Subgroup E)
    (hM : M ≤ borelPreimage p) (χ : M →* ℂˣ) : Submodule ℂ (E → ℂ) where
  carrier := {f | Continuous f ∧ IsArchimedeanSmooth p f ∧ HasFiniteLevel p f ∧
    IsBorelInducedLaw p U M hM χ f}
  add_mem' := by
    rintro f₁ f₂ ⟨c₁, s₁, l₁, m₁, u₁⟩ ⟨c₂, s₂, l₂, m₂, u₂⟩
    refine ⟨c₁.add c₂, s₁.add s₂, l₁.add l₂, fun m e => ?_, fun h x e => ?_⟩
    · simp only [Pi.add_apply, m₁ m e, m₂ m e]
      ring
    · simp only [Pi.add_apply, u₁ h x e, u₂ h x e]
  zero_mem' := ⟨continuous_const, isArchimedeanSmooth_zero (p := p), hasFiniteLevel_zero (p := p),
    fun _ _ => by simp, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨hc, hs, hl, hm, hu⟩
    refine ⟨hc.const_smul c, hs.smul c, hl.smul c, fun m e => ?_, fun h x e => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hm m e]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, hu h x e]

theorem mem_borelInducedFunctions (U : UnipotentLiftFamily p s) (M : Subgroup E)
    (hM : M ≤ borelPreimage p) (χ : M →* ℂˣ) (f : E → ℂ) :
    f ∈ borelInducedFunctions p U M hM χ ↔ Continuous f ∧ IsArchimedeanSmooth p f ∧
      HasFiniteLevel p f ∧ IsBorelInducedLaw p U M hM χ f :=
  Iff.rfl

end Induced

section RationalTorus

variable (s : RationalGL K r →* E)

/-- The functions on `E` left invariant under `s(T(K))`, the image of the rational diagonal
torus: `f(s(t) e) = f(e)` for every diagonal matrix `t` with entries in `Kˣ`. -/
def rationalTorusInvariantFunctions : Submodule ℂ (E → ℂ) where
  carrier := {f | ∀ (t : Fin r → Kˣ) (e : E),
    f (s (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * e) = f e}
  add_mem' := fun h₁ h₂ t e => by simp only [Pi.add_apply, h₁ t e, h₂ t e]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ h t e => by simp only [Pi.smul_apply, h t e]

omit [NumberField K] in
theorem mem_rationalTorusInvariantFunctions (f : E → ℂ) :
    f ∈ rationalTorusInvariantFunctions s ↔ ∀ (t : Fin r → Kˣ) (e : E),
      f (s (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * e) = f e :=
  Iff.rfl

end RationalTorus

end Langlands.Covering.GenuineAutomorphic
