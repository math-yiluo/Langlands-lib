import Langlands.Representation.RealReductive.Bridge.HarishChandraParameterLine
import Langlands.Representation.RealReductive.Bridge.BasicLineInfinitesimalCharacter
import Langlands.Representation.RealReductive.HarishChandraParameterExistenceStatement

/-! # Polynomial infinitesimal characters along lines of basic representations

For a real reductive group of inner type, the infinitesimal character of normalized induction
(Knapp 1986, Proposition 8.22) and the existence of Harish-Chandra parameters (Knapp 1986,
Proposition 8.21) show that along a line `ν₀ + s α` of continuous parameters the Harish-Chandra
parameter of `π_{δ, ν₀ + s α}` moves along an affine line, so central elements act through
polynomials in `s`; finiteness of the Weyl fibres makes one of these polynomials nonconstant. -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra Polynomial
open Langlands.Algebra.LieCentralRadical (baseChangeHom)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Linear forms on the complexification of a real Lie subalgebra `H` are determined by their
values on the elements `1 ⊗ h`, `h ∈ H`, here parametrized through a real linear equivalence
`e : M ≃ H`. -/
theorem LinearMap.eq_of_eq_on_complexifiedSubalgebra {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    (H : LieSubalgebra ℝ L) {M : Type*} [AddCommGroup M] [Module ℝ M] (e : M ≃ₗ[ℝ] H)
    (Λ Λ' : (baseChangeHom (K := ℂ) H.incl).range →ₗ[ℂ] ℂ)
    (h : ∀ m : M, Λ ((baseChangeHom (K := ℂ) H.incl).rangeRestrict (1 ⊗ₜ[ℝ] e m)) =
      Λ' ((baseChangeHom (K := ℂ) H.incl).rangeRestrict (1 ⊗ₜ[ℝ] e m))) :
    Λ = Λ' := by
  ext y
  obtain ⟨x, rfl⟩ := (baseChangeHom (K := ℂ) H.incl).surjective_rangeRestrict y
  refine TensorProduct.inductionOn x (fun c k => ?_) (fun x y hx hy => ?_)
  · obtain ⟨m, rfl⟩ := e.surjective k
    have hc : c ⊗ₜ[ℝ] e m = c • ((1 : ℂ) ⊗ₜ[ℝ] e m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, map_smul, h m]
  · simp only [map_add, hx, hy]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Basic data `(P, δ, ν₀)` come with a θ-stable Cartan subalgebra of the Lie algebra of the
zero Levi `M₀` and an infinitesimal character of `δ` on its Harish-Chandra space. -/
def BasicDataInfinitesimalCharacterData (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν₀ : P.ComplexDual), P.IsBasicData δ ν₀ →
    (∃ T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra, P.zeroLevi.IsThetaStableCartan T) ∧
      ∃ χσ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ,
        HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi δ.toFrechet χσ

/-- **Polynomial infinitesimal characters along lines.** For a real reductive group of inner
type, the infinitesimal character of normalized induction, the existence of Harish-Chandra
parameters, and infinitesimal characters of the inducing data give, along every line of
continuous parameters of basic data, a central element acting through a nonconstant
polynomial. -/
theorem basicLinePolynomialInfinitesimalCharacter_of_induced (R : RealReductiveGroup 𝔸 G)
    (hR : R.IsInnerType) (hS55 : InducedInfinitesimalCharacterStatement.{u, v, w})
    (hHC : HarishChandraParameterExistenceStatement.{u})
    (hδ : BasicDataInfinitesimalCharacterData.{u, v, w} R) :
    BasicLinePolynomialInfinitesimalCharacter.{u, v, w} R := by
  classical
  intro P δ ν₀ α hbasic hα
  obtain ⟨⟨T, hT⟩, χσ, hχσ⟩ := hδ P δ ν₀ hbasic
  obtain ⟨H, e, -, -, hTC, hHCs, -, -, horbit, hrest⟩ := hS55 𝔸 G R P hR T hT
  obtain ⟨Λσ, hΛσ⟩ := hHC _ _ hTC χσ
  obtain ⟨hex, hfib⟩ := hrest δ Λσ χσ hΛσ hχσ
  obtain ⟨Λ₀, χ₀, hag₀, hp₀, -⟩ := hex ν₀
  obtain ⟨Λ₁', -, hag₁, -, -⟩ := hex (ν₀ + α)
  -- the parameters `Λ₀ + s (Λ₁' - Λ₀)` agree with `ν₀ + s α`
  have hagree : ∀ (s : ℂ) (a : P.splitPart) (t : T),
      (Λ₀ + s • (Λ₁' - Λ₀)) ((baseChangeHom (K := ℂ) H.incl).rangeRestrict
          (1 ⊗ₜ[ℝ] e (a, t))) =
        Λσ ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)) +
          (ν₀ + s • α) a := by
    intro s a t
    have h₀ := hag₀ a t
    have h₁ := hag₁ a t
    have hν₁ : (ν₀ + α) a = ν₀ a + α a := rfl
    have hνs : (ν₀ + s • α) a = ν₀ a + s * α a := rfl
    rw [hν₁] at h₁
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, h₀, h₁, hνs,
      smul_eq_mul]
    ring
  -- each line point has the line parameter
  have hline : ∀ s : ℂ, ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
      IsHarishChandraParameter _ (Λ₀ + s • (Λ₁' - Λ₀)) χ ∧
        HasInfinitesimalCharacterOnHarishChandraModule R
          (P.normalizedInduction δ (ν₀ + s • α)).toFrechet χ := by
    intro s
    obtain ⟨Λ, χ, hag, hp, hinf⟩ := hex (ν₀ + s • α)
    have hΛ : Λ = Λ₀ + s • (Λ₁' - Λ₀) :=
      LinearMap.eq_of_eq_on_complexifiedSubalgebra H e _ _
        (fun m => (hag m.1 m.2).trans (hagree s m.1 m.2).symm)
    exact ⟨χ, hΛ ▸ hp, hinf⟩
  obtain ⟨B₀, X₀, hX₀, -⟩ := id hp₀
  choose p hp using fun z =>
    exists_polynomial_isHarishChandraParameter hHCs B₀ hX₀ Λ₀ (Λ₁' - Λ₀) z
  by_cases hdeg : ∃ z, 0 < (p z).natDegree
  · obtain ⟨z, hz⟩ := hdeg
    refine ⟨z, p z, hz, fun s => ?_⟩
    obtain ⟨χ, hχp, hinf⟩ := hline s
    exact ⟨χ, hinf, hp z s χ hχp⟩
  · exfalso
    push Not at hdeg
    choose χ hχp _ using hline
    have hconst : ∀ s, χ s = χ 0 := fun s => AlgHom.ext fun z => by
      have h₁ := hp z s _ (hχp s)
      have h₂ := hp z 0 _ (hχp 0)
      rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (hdeg z)), eval_C] at h₁ h₂
      exact h₁.trans h₂.symm
    have hχ₀ : IsHarishChandraParameter _ Λ₀ (χ 0) := by
      simpa only [zero_smul, add_zero] using hχp 0
    have hmem : ∀ s : ℂ, ν₀ + s • α ∈
        {ν | ∃ w : absoluteWeylGroup _, ∀ (a : P.splitPart) (t : T),
          (w.1 Λ₀) ((baseChangeHom (K := ℂ) H.incl).rangeRestrict (1 ⊗ₜ[ℝ] e (a, t))) =
            Λσ ((baseChangeHom (K := ℂ) T.incl).rangeRestrict (1 ⊗ₜ[ℝ] t)) + ν a} := by
      intro s
      obtain ⟨w, hw⟩ := (horbit Λ₀ (Λ₀ + s • (Λ₁' - Λ₀))).1
        ⟨χ 0, hχ₀, hconst s ▸ hχp s⟩
      exact ⟨w, fun a t => hw ▸ hagree s a t⟩
    have hinj : Function.Injective fun s : ℂ => ν₀ + s • α := fun s s' h =>
      smul_left_injective ℂ hα (add_left_cancel h)
    exact (Set.infinite_of_injective_forall_mem hinj hmem) (hfib Λ₀).2.1

end Langlands.RealReductive
