import Langlands.Stabilization.Local.Weighted.Expansions.RhoInduction
import Langlands.Stabilization.Local.Weighted.Expansions.ClassInductionProof
import Langlands.Stabilization.Local.Weighted.Expansions.RationalRhoLawsProof

/-! # Passing from the scalar induction formula to geometric distributions

This file proves `RhoInductionStatement`, the lemma of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.10 ("Termes `ρ_J`
et induction"), printed pp. 296–299, in the form
`ρ_J^G(γ^M, a) = ∑_{L, J'} d_R^G(M, L) ρ_{J'}^L(γ, a)^M` on the explicit
distribution-valued representatives `rhoValue`, together with the identification
of these representatives with the tensor coefficients `rhoJ` and `rationalRhoJ`
of II.3.2(5), p. 282. The scalar identity for one pair of orbital generators is
`classInduction`; the argument here is linear algebra in the two orbital bases. -/

noncomputable section
open Filter Topology Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z s u' v' z' e
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ι κ : Type*}

/-- The diagonal operator `rhoValue B x` multiplies the basis vector `B i` by `x i`. -/
lemma rhoValue_basis (B : Module.Basis ι ℂ V) (x : ι → ℂ) (i : ι) :
    rhoValue B x (B i) = x i • B i := by
  rw [rhoValue, Module.Basis.constr_basis]

/-- A linear map `R` into germs that sends each `B i` to `l (B i)` times the germ of
`x i` is the germ of the pointwise pairing of `l` with `rhoValue B (x · a) γ`. -/
private lemma rhoValue_test {F : Type s} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] (B : Module.Basis ι ℂ V)
    (x : ι → Torus F I → ℂ) (l : Module.Dual ℂ V) (R : V →ₗ[ℂ] Germ (atOne F I) ℂ)
    (h : ∀ i, R (B i) = l (B i) • germ F I (x i)) (γ : V) :
    R γ = germ F I (fun a => l (rhoValue B (fun i => x i a) γ)) := by
  let g : V →ₗ[ℂ] (Torus F I → ℂ) := LinearMap.pi (fun a =>
    l.comp (rhoValue B (fun i => x i a)))
  have he : R = (germ F I).comp g := by
    apply B.ext
    intro i
    have hg : g (B i) = l (B i) • x i := by
      funext a
      change l (rhoValue B (fun j => x j a) (B i)) = l (B i) • x i a
      rw [rhoValue_basis, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [h, LinearMap.comp_apply, hg, map_smul]
  exact LinearMap.congr_fun he γ

/-- The tested coefficients `rhoJ` and `rationalRhoJ` are the germs of the pointwise
representatives `rhoValue` (MW II.3.2(5), p. 282). -/
theorem rhoValue_paired : RhoValueStatement.{u,v,w,z,s} := by
  intro A p T _ _ r ι B F _ _ _ _ _ I _ S n J b
  constructor
  · obtain ⟨hb, h⟩ := rhoEvaluation A p T r ι B F I S n J b
    refine ⟨hb, fun γ f => ?_⟩
    let U' := U F S n J
    exact rhoValue_test B (fun i => classSum F S n J (b i)) (orbitalTest p r f)
      (U'.subtype ∘ₗ (testCoefficient U' (orbitalTest p r)).flip f ∘ₗ
        rhoJ p r B F S n J b hb) (fun i => ((h i).2 f).1) γ
  · intro N hN
    obtain ⟨hb, h⟩ := rationalRhoEvaluation A p T r ι B F I N hN S n J b
    refine ⟨hb, fun γ f => ?_⟩
    let U' := rationalU F N S n J
    exact rhoValue_test B (fun i => rationalClassSum F N S n J (b i)) (orbitalTest p r f)
      (U'.subtype ∘ₗ (testCoefficient U' (orbitalTest p r)).flip f ∘ₗ
        rationalRhoJ F N p r B S n J b hb) (fun i => ((h i).2 f).1) γ

/-- If the scalars `x j` are equal to `d` on the support of `v` in the basis `C`,
then `rhoValue C x v = d • v`. -/
lemma rhoValue_on_support (C : Module.Basis κ ℂ W) (v : W) (x : κ → ℂ) (d : ℂ)
    (h : ∀ j ∈ (C.repr v).support, x j = d) : rhoValue C x v = d • v := by
  rw [← C.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, rhoValue_basis, h j hj, smul_comm]

/-- Induction of diagonal operators along a filter: if, eventually along `p`, the
scalar of every `C j` in the support of `P (B i)` is the weighted sum of the scalars
of `B i`, then eventually `rhoValue C (x a) (P γ)` is the corresponding weighted sum
of the images under `P` of the lower representatives. -/
lemma rhoValue_induce {X Λ H : Type*} (p : Filter X)
    (B : Module.Basis ι ℂ V) (C : Module.Basis κ ℂ W) (P : V →ₗ[ℂ] W)
    (S : Finset Λ) (T : Λ → Finset H) (d : Λ → ℂ)
    (x : X → κ → ℂ) (y : X → Λ → H → ι → ℂ)
    (h : ∀ i, ∀ j ∈ (C.repr (P (B i))).support, ∀ᶠ a in p,
      x a j = ∑ L ∈ S, ∑ J ∈ T L, d L * y a L J i) (γ : V) :
    ∀ᶠ a in p, rhoValue C (x a) (P γ) =
      ∑ L ∈ S, ∑ J ∈ T L, d L • P (rhoValue B (y a L J) γ) := by
  have hγ : γ ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; trivial
  induction hγ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    filter_upwards [(eventually_all_finset _).mpr (h i)] with a ha
    rw [rhoValue_on_support C _ _ _ ha]
    simp only [Finset.sum_smul, rhoValue_basis, map_smul, mul_smul]
  | zero => simp
  | add v w _ _ hv hw =>
    filter_upwards [hv, hw] with a ha hb
    simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]
  | smul c v _ hv =>
    filter_upwards [hv] with a ha
    simp only [map_smul, ha, Finset.smul_sum, smul_comm c]

/-- The lemma of MW II.3.10, p. 297, on the representatives `rhoValue`, pointwise
for integral roots and near one for roots with a common positive denominator. -/
theorem rhoInduction : RhoInductionStatement.{u,v,w,z,s,u',v',z',e} := by
  refine ⟨rhoValue_paired, ?_⟩
  intro A A' p q r hr ι κ B C E _ _ _ I K _ _ D χ ψ c ρ τ P h F _ _ _ _ _ J γ
  let d := fun L => (descentD D.aG D.aR D.aM L : ℂ)
  constructor
  · exact eventually_top.mp <|
      rhoValue_induce (⊤ : Filter (Torus F I)) B C P D.levis (fun L => D.above L J) d
      (fun a j => classSum F D.T D.n J (basisWeight χ (ρ j)) a)
      (fun a L J' i => classSum F (D.lower L) D.n J' (basisWeight ψ (τ i)) (torusMap D.M a))
      (fun i j hj => eventually_top.mpr
        (classInduction E I K D χ ψ c (ρ j) (τ i) (h i j hj) J F).1) γ
  · intro N hN
    exact rhoValue_induce (𝓝 (1 : Torus F I)) B C P D.levis (fun L => D.above L J) d
      (fun a j => rationalClassSum F N D.T D.n J (basisWeight χ (ρ j)) a)
      (fun a L J' i => rationalClassSum F N (D.lower L) D.n J' (basisWeight ψ (τ i))
        (torusMap D.M a))
      (fun i j hj => (classInduction E I K D χ ψ c (ρ j) (τ i) (h i j hj) J F).2 N hN) γ

end Langlands.Stabilization.Local.Weighted.Expansions
