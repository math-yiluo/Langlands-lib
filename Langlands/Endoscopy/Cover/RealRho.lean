import Langlands.Endoscopy.Cover.RealTorus
import Langlands.Representation.RealReductive.InvariantIntegral

/-! # The real comparison for the Cartan ρ-cover -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Langlands.RealReductive Representation

universe u v w r s t

/-- Logarithms of the positive roots on the inverse image of the real Cartan
in the universal cover of the complex Cartan. The periods are indexed by
cocharacters. Conjugation permutes the roots up to sign on periods. -/
structure CartanLogarithms {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    {Γ M : Type w} [Group Γ] [AddCommGroup M] (c : RealConjugation Γ) (ρ : Representation ℤ Γ M)
    {A : Type r} [Group A] [TopologicalSpace A]
    (D : GroupExtension (RealKernel ρ) A (R.cartanSubgroup 𝔥))
    (Y : Type s) [Group Y] [TopologicalSpace Y] where
  proj : Y →ₜ* A
  quotient : IsOpenQuotientMap proj
  period : M → Y
  period_proj : ∀ m, proj (period m) = D.inl (.ofAdd (Coinvariants.mk ρ m))
  relation : ∀ y, proj y = 1 → ∃ m, y = period (ρ c.σ m) * (period m)⁻¹
  log : P → Y → ℂ
  continuous : ∀ a, Continuous (log a)
  add : ∀ a x y, log a (x * y) = log a x + log a y
  root : ∀ a y, Complex.exp (log a y) = (R.cartanRootCharacter 𝔥 a.val (D.rightHom (proj y)) : ℂ)
  perm : P ≃ P
  conjugation : ∀ a m, log a (period (ρ c.σ m)) = log (perm a) (period m) ∨
    log a (period (ρ c.σ m)) = -log (perm a) (period m)

/-- The finite character is determined by the half-sum on periods. The
isomorphism with the Cartan ρ-cover preserves projection and central signs
and evaluates by the half-sum on every logarithmic lift. -/
def RealRhoStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (R : RealReductiveGroup 𝔸 G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (𝔥 →ₗ[ℝ] ℂ)) {Γ M : Type w} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [AddCommGroup M] (c : RealConjugation Γ) (ρ : Representation ℤ Γ M)
    [TopologicalSpace (RealKernel ρ)] [DiscreteTopology (RealKernel ρ)]
    {A : Type r} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (D : GroupExtension (RealKernel ρ) A (R.cartanSubgroup 𝔥))
    (_ : D.inl.range ≤ Subgroup.center A) (_ : TopologicalGroup.IsSES D.inl D.rightHom)
    {Y : Type s} [Group Y] [TopologicalSpace Y] (L : CartanLogarithms R 𝔥 P c ρ D Y)
    {E : Type t} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [LocallyCompactSpace E] (S : GroupExtension (PontryaginDual (TwoCocycle ρ)) E (R.cartanSubgroup 𝔥))
    (hc : S.inl.range ≤ Subgroup.center E) (_ : TopologicalGroup.IsSES S.inl S.rightHom)
    (z : A →ₜ* E), (∀ k, z (D.inl k) = S.inl (realKernelMap c ρ k)) →
    (∀ x, S.rightHom (z x) = D.rightHom x) →
    ∃! χ : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity 2 ℂ,
      (∀ m, ((realRestriction c ρ 2 χ (.ofAdd (Coinvariants.mk ρ m)) : ℂˣ) : ℂ) =
        ∏ a : P, Complex.exp (L.log a (L.period m) / 2)) ∧
      ∃ e : FinitePushout S hc χ ≃ₜ* R.rhoCover 𝔥 P,
        (∀ x, (e x).val.1 = (finiteExtension S hc χ).rightHom x) ∧
        (∀ b, (e ((finiteExtension S hc χ).inl b)).val.2 = b.val) ∧
        ∀ y, ((e (toFinitePushout S hc χ (z (L.proj y)))).val.2 : ℂ) =
          ∏ a : P, Complex.exp (L.log a y / 2)

end Langlands.Endoscopy.Cover
