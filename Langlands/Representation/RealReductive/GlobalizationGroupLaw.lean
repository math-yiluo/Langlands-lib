import Langlands.Representation.RealReductive.GlobalExponential
import Langlands.Representation.RealReductive.KCompatibility
import Langlands.Representation.RealReductive.CartanDecompositionProof

/-!
# The group law of the globalized operators

Let `(ρ, π)` be an admissible `(𝔤, K)`-module for a linear real reductive group
`R : RealReductiveGroup 𝔸 G` with a positive definite `K`-invariant form `b` that is skew under
`𝔤`, and let `H` be the completion of `V` for `b`. The module `GlobalExponential` provides
isometries `Ug X` of `H` for `X ∈ 𝔤` (the exponential series of `π(1 ⊗ X)`, extended by powers),
and `UnitaryCompletion.kRep b` is the unitary representation of `K` on `H`.

Every `g ∈ G` is uniquely `g = exp(Y) k` with `Y ∈ 𝔭`, `k ∈ K` (the Cartan decomposition applied
to `g⁻¹`). This module defines `globalRep g = Ug Y ∘ kRep k` and proves that `globalRep` is a
strongly continuous homomorphism `G → (H →L[ℂ] H)` of isometries extending `kRep`, with
`globalRep (exp X) = Ug X` for every `X ∈ 𝔤` (`globalHom`, `globalRep_exp`).

The proof of multiplicativity is by uniqueness for a linear differential equation. At `exp Y`,
the curve `exp(Y) exp(rZ) = exp(W r) κ r` has a polar part `W r = -½ log((g r)⁻¹† (g r)⁻¹)`
that is differentiable in `r` (`RealReductiveGroup.exists_logGram_extension`); near `r = 0`,
`Ug (W r) = Ug Y ∘ U (δ r)` with `exp (δ r) = exp(-Y) exp(W r)` (the near-diagonal law
`GlobalExponential.eventually_Ug_eq`), and `κ r = exp(-δ r) exp(r Z)` is a curve in `K` with
tangent `Z - δ'(0)`. The product rule then gives
`d/dr globalRep (g exp(rZ)) ι u = globalRep g (ι (π(1 ⊗ Z) u))` at `r = 0` for every `g`, and
`r ↦ globalRep (g exp(rZ)) - globalRep g ∘ Ug (r Z)` vanishes on `ι V` by
`OperatorExp.eq_zero_of_hasDerivAt_op_global`.
-/

noncomputable section

open scoped Topology InnerProductSpace TensorProduct
open Filter Asymptotics

set_option autoImplicit false

namespace Langlands.Analysis.OperatorExp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Product rule for isometries**: if `f` has derivative `f'` at `t`, `s ↦ A s (f t)` has
derivative `a'` at `t`, and `s ↦ A s f'` is continuous at `t`, then `s ↦ A s (f s)` has
derivative `A t f' + a'` at `t`. -/
theorem hasDerivAt_isometry_apply (A : ℝ → H →ₗᵢ[ℂ] H) {f : ℝ → H} {f' a' : H} {t : ℝ}
    (hf : HasDerivAt f f' t) (hA : HasDerivAt (fun s => A s (f t)) a' t)
    (hc : ContinuousAt (fun s => A s f') t) :
    HasDerivAt (fun s => A s (f s)) (A t f' + a') t := by
  rw [hasDerivAt_iff_isLittleO] at hf hA ⊢
  have h1 : (fun s => A s (f s - f t - (s - t) • f')) =o[𝓝 t] fun s => s - t :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun s => by
      rw [one_mul, LinearIsometry.norm_map])).trans_isLittleO hf
  have h2 : (fun s => (s - t) • (A s f' - A t f')) =o[𝓝 t] fun s => s - t := by
    have h0 : (fun s => A s f' - A t f') =o[𝓝 t] (fun _ => (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hc)
    simpa using (isBigO_refl (fun s : ℝ => s - t) (𝓝 t)).smul_isLittleO h0
  refine ((h1.add h2).add hA).congr_left fun s => ?_
  have e : A s ((s - t) • f') = (s - t) • A s f' := (A s).toLinearMap.map_smul_of_tower _ _
  rw [map_sub, map_sub, e]
  simp only [smul_sub, smul_add]
  abel

/-- A complex-linear continuous operator applied to a differentiable curve. -/
theorem hasDerivAt_clm_apply (T : H →L[ℂ] H) {f : ℝ → H} {f' : H} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s => T (f s)) (T f') t :=
  (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

end Langlands.Analysis.OperatorExp

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura

universe u v w

namespace GlobalizationGroupLaw

open RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The Cartan homeomorphism `K × 𝔭 ≃ₜ G`, `(k, X) ↦ k exp X`. -/
def cartanHomeomorph : (R.maximalCompact × R.pSpace) ≃ₜ G :=
  (cartanDecomposition 𝔸 G R).1.choose

theorem cartanHomeomorph_apply (k : R.maximalCompact) (X : R.pSpace) :
    cartanHomeomorph R (k, X) = (k : G) * R.exp (X : R.lieAlgebra) := by
  rw [cartanHomeomorph, (cartanDecomposition 𝔸 G R).1.choose_spec, cartanMap_apply]

/-- The `𝔭`-component of the left Cartan decomposition `g = exp (polarPart g) * compactPart g`. -/
def polarPart (g : G) : R.pSpace := -((cartanHomeomorph R).symm g⁻¹).2

/-- The `K`-component of the left Cartan decomposition `g = exp (polarPart g) * compactPart g`. -/
def compactPart (g : G) : R.maximalCompact := ((cartanHomeomorph R).symm g⁻¹).1⁻¹

theorem symm_inv_mul (g : G) :
    (((cartanHomeomorph R).symm g⁻¹).1 : G) * R.exp (((cartanHomeomorph R).symm g⁻¹).2 :
      R.lieAlgebra) = g⁻¹ :=
  (cartanHomeomorph_apply R _ _).symm.trans ((cartanHomeomorph R).apply_symm_apply g⁻¹)

theorem exp_polarPart_mul (g : G) :
    R.exp (polarPart R g : R.lieAlgebra) * (compactPart R g : G) = g := by
  rw [polarPart, compactPart, Submodule.coe_neg, R.exp_neg, InvMemClass.coe_inv, ← mul_inv_rev,
    symm_inv_mul, inv_inv]

/-- Uniqueness of the left Cartan decomposition. -/
theorem polarPart_eq {g : G} {Y : R.pSpace} {k : R.maximalCompact}
    (h : R.exp (Y : R.lieAlgebra) * (k : G) = g) : polarPart R g = Y ∧ compactPart R g = k := by
  have hg : g⁻¹ = cartanHomeomorph R (k⁻¹, -Y) := by
    rw [cartanHomeomorph_apply, ← h, mul_inv_rev, Submodule.coe_neg, R.exp_neg,
      InvMemClass.coe_inv]
  have hs : (cartanHomeomorph R).symm g⁻¹ = (k⁻¹, -Y) := by
    rw [hg, Homeomorph.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rw [polarPart, hs, neg_neg]
  · rw [compactPart, hs, inv_inv]

theorem polarPart_exp_mul (Y : R.pSpace) (k : R.maximalCompact) :
    polarPart R (R.exp (Y : R.lieAlgebra) * (k : G)) = Y :=
  (polarPart_eq R rfl).1

theorem compactPart_exp_mul (Y : R.pSpace) (k : R.maximalCompact) :
    compactPart R (R.exp (Y : R.lieAlgebra) * (k : G)) = k :=
  (polarPart_eq R rfl).2

theorem continuous_polarPart : Continuous (polarPart R) :=
  (continuous_snd.comp ((cartanHomeomorph R).symm.continuous.comp continuous_inv)).neg

theorem continuous_compactPart : Continuous (compactPart R) :=
  (continuous_fst.comp ((cartanHomeomorph R).symm.continuous.comp continuous_inv)).inv

/-- `log ((k exp X)† (k exp X)) = 2 X` for `k ∈ K`, `X ∈ 𝔭`. -/
theorem logGram_mul_exp (k : R.maximalCompact) (X : R.pSpace) :
    R.logGram ((k : G) * R.exp (X : R.lieAlgebra)) = (2 : ℝ) • ((X : R.lieAlgebra) : 𝔸) := by
  let x := ((X : R.lieAlgebra) : 𝔸)
  have hσ : R.dagger x = x := R.mem_pSpace.mp X.property
  have hk := (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property
  refine R.logGram_eq_of_exp _ (by rw [R.dagger.apply_smul, hσ]) ?_
  simp only [map_mul, Units.val_mul, R.coe_toUnits_exp]
  change NormedSpace.exp ((2 : ℝ) • x) = R.dagger ((R.toUnits (k : G) : 𝔸) * NormedSpace.exp x) *
    ((R.toUnits (k : G) : 𝔸) * NormedSpace.exp x)
  rw [R.dagger.apply_mul, involution_apply_exp, hσ, two_smul ℝ,
    exp_add_of_commute' (Commute.refl x)]
  calc NormedSpace.exp x * NormedSpace.exp x
      = NormedSpace.exp x * (R.dagger (R.toUnits (k : G) : 𝔸) * (R.toUnits (k : G) : 𝔸)) *
          NormedSpace.exp x := by rw [hk, mul_one]
    _ = _ := by simp only [mul_assoc]

/-- The polar part as a logarithm: `polarPart g = -½ log ((g⁻¹)† g⁻¹)`. -/
theorem coe_polarPart (g : G) :
    ((polarPart R g : R.lieAlgebra) : 𝔸) = -((2 : ℝ)⁻¹ • R.logGram g⁻¹) := by
  rw [← symm_inv_mul R g, logGram_mul_exp, smul_smul, polarPart, Submodule.coe_neg,
    Submodule.coe_neg]
  norm_num

/-- Conjugation of the exponential by `K`: `k exp X = exp (Ad(k) X) k`. -/
theorem mul_exp (k : R.maximalCompact) (X : R.lieAlgebra) :
    (k : G) * R.exp X = R.exp (R.maximalCompactAdjoint k X) * (k : G) := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  apply R.toUnits_injective
  apply Units.ext
  simp only [map_mul, Units.val_mul, R.coe_toUnits_exp, coe_maximalCompactAdjoint]
  rw [NormedSpace.exp_units_conj, mul_assoc, Units.inv_mul, mul_one]

/-- `exp (-a) exp a = 1` in `𝔸`. -/
theorem exp_neg_mul_exp (a : 𝔸) : NormedSpace.exp (-a) * NormedSpace.exp a = 1 := by
  rw [← exp_add_of_commute' ((Commute.refl a).neg_left), neg_add_cancel, NormedSpace.exp_zero]

end GlobalizationGroupLaw

namespace UnitaryCompletion

open RealReductiveGroup Langlands.Analysis Langlands.Analysis.OperatorExp GlobalizationGroupLaw

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  (b : Langlands.InvariantPositiveForm ρ)
  (S : SkewSeries R.lieAlgebra V (FormCompletion.Completion b.toInnerProductCore))

/-- **The globalized operators**: for `g = exp (Y) k` (`Y ∈ 𝔭`, `k ∈ K`),
`globalRep g = Ug Y ∘ kRep k`. -/
def globalRep (g : G) :
    FormCompletion.Completion b.toInnerProductCore →L[ℂ]
      FormCompletion.Completion b.toInnerProductCore :=
  S.Ug (polarPart R g : R.lieAlgebra) * kRep b (compactPart R g)

theorem globalRep_apply (g : G) (x : FormCompletion.Completion b.toInnerProductCore) :
    globalRep b S g x = S.Ug (polarPart R g : R.lieAlgebra) (kRep b (compactPart R g) x) :=
  rfl

theorem globalRep_exp_mul (Y : R.pSpace) (k : R.maximalCompact) :
    globalRep b S (R.exp (Y : R.lieAlgebra) * (k : G)) = S.Ug (Y : R.lieAlgebra) * kRep b k := by
  rw [globalRep, polarPart_exp_mul, compactPart_exp_mul]

theorem globalRep_mul_compact (g : G) (k : R.maximalCompact) :
    globalRep b S (g * (k : G)) = globalRep b S g * kRep b k := by
  have h : g * (k : G) = R.exp (polarPart R g : R.lieAlgebra) * ((compactPart R g * k : _) : G) := by
    rw [Subgroup.coe_mul, ← mul_assoc, exp_polarPart_mul]
  rw [h, globalRep_exp_mul, map_mul, globalRep, mul_assoc]

theorem globalRep_compact (k : R.maximalCompact) : globalRep b S (k : G) = kRep b k := by
  have h := globalRep_exp_mul b S 0 k
  rwa [ZeroMemClass.coe_zero, R.exp_zero, one_mul, S.Ug_zero, one_mul] at h

theorem globalRep_exp_polar (Y : R.pSpace) :
    globalRep b S (R.exp (Y : R.lieAlgebra)) = S.Ug Y := by
  have h := globalRep_exp_mul b S Y 1
  rwa [OneMemClass.coe_one, mul_one, map_one, mul_one] at h

theorem norm_globalRep_apply (g : G) (x : FormCompletion.Completion b.toInnerProductCore) :
    ‖globalRep b S g x‖ = ‖x‖ := by
  rw [globalRep_apply, S.norm_Ug_apply, kRep, FormCompletion.norm_extendRep]

theorem continuous_globalRep (hGK : R.IsGKModule ρ π) :
    Continuous fun p : G × FormCompletion.Completion b.toInnerProductCore =>
      globalRep b S p.1 p.2 := by
  have h1 : Continuous fun p : G × FormCompletion.Completion b.toInnerProductCore =>
      ((polarPart R p.1 : R.lieAlgebra)) :=
    continuous_subtype_val.comp ((continuous_polarPart R).comp continuous_fst)
  have hc : Continuous fun p : G × FormCompletion.Completion b.toInnerProductCore =>
      (compactPart R p.1, p.2) :=
    ((continuous_compactPart R).comp continuous_fst).prodMk continuous_snd
  have h2 := (continuous_kRep b hGK).comp hc
  exact (S.continuous_Ug.comp (h1.prodMk h2)).congr fun p => (globalRep_apply b S p.1 p.2).symm

/-- **The infinitesimal law at `exp Y`**: for `Y ∈ 𝔭`, `Z ∈ 𝔤` and `u ∈ V`, the curve
`r ↦ globalRep (exp Y exp (r Z)) (ι u)` has derivative `Ug Y (ι (π(1 ⊗ Z) u))` at `r = 0`. -/
theorem hasDerivAt_globalRep_exp_mul (hGK : R.IsGKModule ρ π)
    (hι : S.ι = FormCompletion.embed b.toInnerProductCore) (hop : S.op = lieOp R π)
    (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X)
    (Y : R.pSpace) (Z : R.lieAlgebra) (u : V) :
    HasDerivAt (fun r : ℝ => globalRep b S (R.exp (Y : R.lieAlgebra) * R.exp (r • Z)) (S.ι u))
      (S.Ug (Y : R.lieAlgebra) (S.ι (S.op Z u))) 0 := by
  set g : ℝ → G := fun r => R.exp (Y : R.lieAlgebra) * R.exp (r • Z) with hg
  set W : ℝ → R.lieAlgebra := fun r => (polarPart R (g r) : R.lieAlgebra) with hW
  set κ : ℝ → R.maximalCompact := fun r => compactPart R (g r) with hκ
  set δ : ℝ → R.lieAlgebra := fun r => GlobalExponential.dl R (Y : R.lieAlgebra) (W r) with hδ
  have hg0 : g 0 = R.exp (Y : R.lieAlgebra) * ((1 : R.maximalCompact) : G) := by
    simp only [hg, zero_smul, R.exp_zero, OneMemClass.coe_one]
  have hW0 : W 0 = Y := by simp only [hW]; rw [hg0, polarPart_exp_mul]
  have hκ0 : κ 0 = 1 := by simp only [hκ]; rw [hg0, compactPart_exp_mul]
  have hgc : Continuous g :=
    continuous_const.mul (R.continuous_exp.comp (continuous_id.smul continuous_const))
  have hWc : Continuous W := continuous_subtype_val.comp ((continuous_polarPart R).comp hgc)
  have hgW : ∀ r, R.exp (W r) * (κ r : G) = g r := fun r => exp_polarPart_mul R (g r)
  have hexpY : NormedSpace.exp (-((Y : R.lieAlgebra) : 𝔸)) *
      NormedSpace.exp ((Y : R.lieAlgebra) : 𝔸) = 1 := exp_neg_mul_exp _
  have hδ0 : δ 0 = 0 := by
    simp only [hδ, GlobalExponential.dl]
    rw [hW0, hexpY, expPartialHomeomorph_symm_one, map_zero]
  have hWt : Tendsto W (𝓝 0) (𝓝 (Y : R.lieAlgebra)) := hW0 ▸ hWc.tendsto 0
  have hev1 := hWt.eventually (GlobalExponential.eventually_dl R (Y : R.lieAlgebra))
  have hev2 := hWt.eventually (GlobalExponential.eventually_Ug_eq R S hbr (Y : R.lieAlgebra))
  -- differentiability of the polar part
  have hexpd : ∀ x : 𝔸, DifferentiableAt ℝ (NormedSpace.exp : 𝔸 → 𝔸) x := fun x =>
    (contDiff_exp 𝔸 (n := 1)).differentiable one_ne_zero x
  have hginv : ∀ r : ℝ, ((R.toUnits (g r)⁻¹ : 𝔸ˣ) : 𝔸) =
      NormedSpace.exp (-(r • ((Z : R.lieAlgebra) : 𝔸))) *
        NormedSpace.exp (-((Y : R.lieAlgebra) : 𝔸)) := by
    intro r
    have h : (g r)⁻¹ = R.exp (-(r • Z)) * R.exp (-(Y : R.lieAlgebra)) := by
      simp only [hg, mul_inv_rev, R.exp_neg]
    rw [h, map_mul, Units.val_mul, R.coe_toUnits_exp, R.coe_toUnits_exp]
    rfl
  obtain ⟨f, hf, hfe⟩ := R.exists_logGram_extension (g 0)⁻¹
  have hcd : DifferentiableAt ℝ (fun r : ℝ => NormedSpace.exp (-(r • ((Z : R.lieAlgebra) : 𝔸))) *
      NormedSpace.exp (-((Y : R.lieAlgebra) : 𝔸))) 0 :=
    ((hexpd _).comp (0 : ℝ) ((differentiableAt_id.smul_const _).neg)).mul_const _
  have hf' : DifferentiableAt ℝ f (NormedSpace.exp (-((0 : ℝ) • ((Z : R.lieAlgebra) : 𝔸))) *
      NormedSpace.exp (-((Y : R.lieAlgebra) : 𝔸))) := by
    rw [← hginv 0]
    exact hf.differentiableAt (by simp)
  have hWd : DifferentiableAt ℝ (fun r => ((W r : R.lieAlgebra) : 𝔸)) 0 := by
    have h1 : DifferentiableAt ℝ (fun r : ℝ => -((2 : ℝ)⁻¹ •
        f (NormedSpace.exp (-(r • ((Z : R.lieAlgebra) : 𝔸))) *
          NormedSpace.exp (-((Y : R.lieAlgebra) : 𝔸))))) 0 := by
      have h := ((hf'.comp (0 : ℝ) hcd).const_smul ((2 : ℝ)⁻¹)).neg
      exact h
    refine h1.congr_of_eventuallyEq ?_
    have hct : Tendsto (fun r => (g r)⁻¹) (𝓝 0) (𝓝 (g 0)⁻¹) := hgc.inv.tendsto 0
    filter_upwards [hct.eventually hfe] with r hr
    simp only [hW]
    rw [coe_polarPart, ← hr, hginv]
  -- differentiability of `δ`
  have hx : DifferentiableAt ℝ (fun r => NormedSpace.exp (-((Y : R.lieAlgebra) : 𝔸)) *
      NormedSpace.exp ((W r : R.lieAlgebra) : 𝔸)) 0 :=
    ((hexpd _).comp (0 : ℝ) hWd).const_mul _
  have hsymm : DifferentiableAt ℝ (expPartialHomeomorph 𝔸).symm
      (NormedSpace.exp (-((Y : R.lieAlgebra) : 𝔸)) * NormedSpace.exp ((W 0 : R.lieAlgebra) : 𝔸)) := by
    rw [hW0, hexpY]
    exact ((contDiffOn_expPartialHomeomorph_symm 𝔸 (n := 1)).contDiffAt
      ((expPartialHomeomorph 𝔸).open_target.mem_nhds
        (one_mem_expPartialHomeomorph_target 𝔸))).differentiableAt one_ne_zero
  have hδd : DifferentiableAt ℝ δ 0 :=
    (subspaceProj R.lieAlgebra.toSubmodule).differentiableAt.comp (0 : ℝ) (hsymm.comp (0 : ℝ) hx)
  set δ' := deriv δ 0 with hδ'
  have hδD : HasDerivAt δ δ' 0 := hδd.hasDerivAt
  have hδt : Tendsto δ (𝓝 0) (𝓝 0) := hδ0 ▸ hδd.continuousAt.tendsto
  have hev3 : ∀ᶠ r in 𝓝 0, S.R * ‖δ r‖ < 1 := by
    have h : Tendsto (fun r => S.R * ‖δ r‖) (𝓝 0) (𝓝 (S.R * ‖(0 : R.lieAlgebra)‖)) :=
      hδt.norm.const_mul S.R
    rw [norm_zero, mul_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  have hexpδ : ∀ᶠ r in 𝓝 0, NormedSpace.exp ((δ r : R.lieAlgebra) : 𝔸) =
      NormedSpace.exp (-((Y : R.lieAlgebra) : 𝔸)) * NormedSpace.exp ((W r : R.lieAlgebra) : 𝔸) := by
    filter_upwards [hev1] with r hr
    have h2 := hr.2
    change ((δ r : R.lieAlgebra) : 𝔸) = _ at h2
    rw [h2]
    exact (expPartialHomeomorph 𝔸).right_inv hr.1
  -- the compact part in `𝔸`
  have hκe : ∀ᶠ r in 𝓝 0, ((R.toUnits (κ r : G) : 𝔸ˣ) : 𝔸) =
      NormedSpace.exp (-((δ r : R.lieAlgebra) : 𝔸)) *
        NormedSpace.exp (r • ((Z : R.lieAlgebra) : 𝔸)) := by
    filter_upwards [hexpδ] with r hr
    have h1 := congrArg (fun x => ((R.toUnits x : 𝔸ˣ) : 𝔸)) (hgW r)
    simp only [hg, map_mul, Units.val_mul, R.coe_toUnits_exp] at h1
    calc ((R.toUnits (κ r : G) : 𝔸ˣ) : 𝔸)
        = NormedSpace.exp (-((δ r : R.lieAlgebra) : 𝔸)) *
            NormedSpace.exp ((δ r : R.lieAlgebra) : 𝔸) * ((R.toUnits (κ r : G) : 𝔸ˣ) : 𝔸) := by
          rw [exp_neg_mul_exp, one_mul]
      _ = NormedSpace.exp (-((δ r : R.lieAlgebra) : 𝔸)) *
            (NormedSpace.exp (-((Y : R.lieAlgebra) : 𝔸)) *
              (NormedSpace.exp ((W r : R.lieAlgebra) : 𝔸) * ((R.toUnits (κ r : G) : 𝔸ˣ) : 𝔸))) := by
          rw [hr]; simp only [mul_assoc]
      _ = NormedSpace.exp (-((δ r : R.lieAlgebra) : 𝔸)) *
            (NormedSpace.exp (-((Y : R.lieAlgebra) : 𝔸)) * NormedSpace.exp ((Y : R.lieAlgebra) : 𝔸) *
              NormedSpace.exp ((r • Z : R.lieAlgebra) : 𝔸)) := by
          rw [h1, mul_assoc]
      _ = _ := by rw [hexpY, one_mul]; rfl
  -- the tangent of the compact part
  have hexp0 : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) 0 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)).hasFDerivAt
  have hd1 : HasDerivAt (fun r => -((δ r : R.lieAlgebra) : 𝔸)) (-((δ' : R.lieAlgebra) : 𝔸)) 0 :=
    (R.lieAlgebra.toSubmodule.subtypeL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hδD).neg
  have hd2 : HasDerivAt (fun r => NormedSpace.exp (-((δ r : R.lieAlgebra) : 𝔸)))
      (-((δ' : R.lieAlgebra) : 𝔸)) 0 := by
    have h0 : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸)
        (-((δ 0 : R.lieAlgebra) : 𝔸)) := by
      rw [hδ0, ZeroMemClass.coe_zero, neg_zero]; exact hexp0
    have h := h0.comp_hasDerivAt (0 : ℝ) hd1
    rw [one_apply_eq_self] at h
    exact h
  have hd3 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • ((Z : R.lieAlgebra) : 𝔸)))
      ((Z : R.lieAlgebra) : 𝔸) 0 := by
    have h0 : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸)
        ((0 : ℝ) • ((Z : R.lieAlgebra) : 𝔸)) := by
      rw [zero_smul]; exact hexp0
    have h := h0.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const ((Z : R.lieAlgebra) : 𝔸))
    rw [one_apply_eq_self, one_smul] at h
    exact h
  have hpair : R.IsPairTangent κ ((1 : ℂ) ⊗ₜ[ℝ] (Z - δ')) := by
    refine ⟨hκ0, Z - δ', rfl, ?_⟩
    have hv : -((δ' : R.lieAlgebra) : 𝔸) * NormedSpace.exp ((0 : ℝ) • ((Z : R.lieAlgebra) : 𝔸)) +
        NormedSpace.exp (-((δ 0 : R.lieAlgebra) : 𝔸)) * ((Z : R.lieAlgebra) : 𝔸) =
        ((Z - δ' : R.lieAlgebra) : 𝔸) := by
      rw [zero_smul, NormedSpace.exp_zero, hδ0, ZeroMemClass.coe_zero, neg_zero,
        NormedSpace.exp_zero, mul_one, one_mul,
        show ((Z - δ' : R.lieAlgebra) : 𝔸) = (Z : 𝔸) - (δ' : 𝔸) from rfl]
      abel
    rw [← hv]
    exact (hd2.mul hd3).congr_of_eventuallyEq hκe
  -- the derivative of the orbit
  have hfD : HasDerivAt (fun r => S.ι (ρ (κ r) u)) (S.ι (π ((1 : ℂ) ⊗ₜ[ℝ] (Z - δ')) u)) 0 := by
    rw [hι]
    exact FormCompletion.hasDerivAt_orbit_of_isFiniteVector _ (hGK.1 u) κ
      (fun ℓ => hGK.2.2.1 κ _ hpair u ℓ)
  -- the derivative of the isometries
  have hA : HasDerivAt (fun r => S.U (δ r) (S.ι (ρ (κ 0) u))) (S.ι (S.op δ' u)) 0 := by
    rw [hκ0, map_one, Module.End.one_apply]
    have h0 : S.R * ‖δ 0‖ < 1 := by rw [hδ0, norm_zero, mul_zero]; exact one_pos
    have hθ : ∀ X, realOp S.op ((0 : R.lieAlgebra →L[ℝ] R.lieAlgebra) X) =
        realOp S.op X * realOp S.op (δ 0) - realOp S.op (δ 0) * realOp S.op X := by
      intro X; rw [hδ0]; simp
    have h := hasDerivAt_opExp_comp S.R_pos S.bound u hδD h0 0 hθ
    rw [psi_eq_self (by simp)] at h
    have h' : HasDerivAt (fun s => S.ser (δ s) u) (S.ser (δ 0) (S.op δ' u)) 0 := h
    rw [hδ0, S.ser_zero] at h'
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [hev3] with r hr
    exact S.U_ι hr u
  set y := S.ι (π ((1 : ℂ) ⊗ₜ[ℝ] (Z - δ')) u) with hy
  have hc : ContinuousAt (fun r => S.U (δ r) y) 0 := by
    have h0 : S.R * ‖(0 : R.lieAlgebra)‖ < 1 := by rw [norm_zero, mul_zero]; exact one_pos
    have h1 := S.continuousAt_U h0 y
    have h1' : ContinuousAt (fun q : R.lieAlgebra × FormCompletion.Completion b.toInnerProductCore =>
        S.U q.1 q.2) (δ 0, y) := by rw [hδ0]; exact h1
    have h2 : ContinuousAt (fun r => (δ r, y)) 0 := hδd.continuousAt.prodMk continuousAt_const
    have h3 := ContinuousAt.comp (x := (0 : ℝ)) h1' h2
    exact h3
  have hprod := hasDerivAt_isometry_apply (fun r => S.U (δ r)) hfD hA hc
  beta_reduce at hprod
  rw [hδ0, S.U_zero_apply] at hprod
  have hfin := ((S.Ug (Y : R.lieAlgebra)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hprod
  have hval : S.ι (π ((1 : ℂ) ⊗ₜ[ℝ] (Z - δ')) u) + S.ι (S.op δ' u) = S.ι (S.op Z u) := by
    rw [← map_add, hop]
    congr 1
    show π ((1 : ℂ) ⊗ₜ[ℝ] (Z - δ')) u + π ((1 : ℂ) ⊗ₜ[ℝ] δ') u = π ((1 : ℂ) ⊗ₜ[ℝ] Z) u
    rw [← LinearMap.add_apply, ← map_add, ← TensorProduct.tmul_add, sub_add_cancel]
  rw [hval] at hfin
  refine hfin.congr_of_eventuallyEq ?_
  filter_upwards [hev2] with r hr
  show globalRep b S (g r) (S.ι u) = S.Ug (Y : R.lieAlgebra) (S.U (δ r) (S.ι (ρ (κ r) u)))
  rw [globalRep_apply]
  change S.Ug (W r) (kRep b (κ r) (S.ι u)) = _
  rw [hr, hι, kRep, FormCompletion.extendRep_embed]
  rfl

/-- **The infinitesimal law**: for `g ∈ G`, `Z ∈ 𝔤` and `u ∈ V`, the curve
`r ↦ globalRep (g exp (r Z)) (ι u)` has derivative `globalRep g (ι (π(1 ⊗ Z) u))` at `r = 0`. -/
theorem hasDerivAt_globalRep_mul (hGK : R.IsGKModule ρ π)
    (hι : S.ι = FormCompletion.embed b.toInnerProductCore) (hop : S.op = lieOp R π)
    (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X)
    (g : G) (Z : R.lieAlgebra) (u : V) :
    HasDerivAt (fun r : ℝ => globalRep b S (g * R.exp (r • Z)) (S.ι u))
      (globalRep b S g (S.ι (S.op Z u))) 0 := by
  set Y := polarPart R g with hY
  set k := compactPart R g with hk
  have hkι : ∀ v : V, kRep b k (S.ι v) = S.ι (ρ k v) := fun v => by
    rw [hι, kRep, FormCompletion.extendRep_embed]
  have h := hasDerivAt_globalRep_exp_mul b S hGK hι hop hbr Y (R.maximalCompactAdjoint k Z)
    (ρ k u)
  have heq : ∀ r : ℝ, globalRep b S (g * R.exp (r • Z)) (S.ι u) =
      globalRep b S (R.exp (Y : R.lieAlgebra) * R.exp (r • R.maximalCompactAdjoint k Z))
        (S.ι (ρ k u)) := by
    intro r
    have hg : g * R.exp (r • Z) =
        R.exp (Y : R.lieAlgebra) * R.exp (r • R.maximalCompactAdjoint k Z) * (k : G) := by
      conv_lhs => rw [← exp_polarPart_mul R g]
      rw [mul_assoc, mul_exp, map_smul, ← mul_assoc]
    rw [hg, globalRep_mul_compact, mul_apply_eq_comp, hkι]
  have hval : globalRep b S g (S.ι (S.op Z u)) =
      S.Ug (Y : R.lieAlgebra) (S.ι (S.op (R.maximalCompactAdjoint k Z) (ρ k u))) := by
    have hρ : ρ k (lieOp R π Z u) = lieOp R π (R.maximalCompactAdjoint k Z) (ρ k u) := by
      have h1 := rho_lieOp_pow hGK k Z 1 u
      rwa [pow_one, pow_one] at h1
    rw [globalRep_apply, hkι, hop, hρ]
  rw [hval]
  exact h.congr_of_eventuallyEq (Eventually.of_forall heq)

/-- **The right law for exponentials**: `globalRep (g exp Z) = globalRep g ∘ Ug Z`. Both sides,
applied to `ι u` along `s ↦ s Z`, solve `D'(s) = D(s) ∘ π(1 ⊗ Z)` with the same initial value. -/
theorem globalRep_mul_exp (hGK : R.IsGKModule ρ π)
    (hι : S.ι = FormCompletion.embed b.toInnerProductCore) (hop : S.op = lieOp R π)
    (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X)
    (g : G) (Z : R.lieAlgebra) :
    globalRep b S (g * R.exp Z) = globalRep b S g * S.Ug Z := by
  let D : ℝ → V → FormCompletion.Completion b.toInnerProductCore :=
    fun s u => globalRep b S (g * R.exp (s • Z)) (S.ι u) - globalRep b S g (S.Ug (s • Z) (S.ι u))
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u,
      HasDerivAt (fun s => D s u) (D s (realOp S.op Z u)) s := by
    intro s _ u
    have h1 : HasDerivAt (fun r => globalRep b S (g * R.exp (s • Z) * R.exp (r • Z)) (S.ι u))
        (globalRep b S (g * R.exp (s • Z)) (S.ι (S.op Z u))) (s - s) := by
      rw [sub_self]; exact hasDerivAt_globalRep_mul b S hGK hι hop hbr _ Z u
    have h2 : HasDerivAt (fun r => globalRep b S (g * R.exp (r • Z)) (S.ι u))
        (globalRep b S (g * R.exp (s • Z)) (S.ι (S.op Z u))) s := by
      refine (h1.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      show globalRep b S (g * R.exp (r • Z)) (S.ι u) =
        globalRep b S (g * R.exp (s • Z) * R.exp ((r - s) • Z)) (S.ι u)
      rw [mul_assoc, ← R.exp_add_smul, add_sub_cancel]
    have h3 := hasDerivAt_clm_apply (globalRep b S g) (S.hasDerivAt_Ug_smul Z u s)
    exact h2.sub h3
  have hD0 : ∀ u, D 0 u = 0 := by
    intro u
    simp only [D, zero_smul, R.exp_zero, mul_one, S.Ug_zero, one_apply_eq_self, sub_self]
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u, ‖D s u‖ ≤ 2 * ‖(S.ι.restrictScalars ℝ) u‖ := by
    intro s _ u
    calc ‖D s u‖ ≤ ‖globalRep b S (g * R.exp (s • Z)) (S.ι u)‖ +
          ‖globalRep b S g (S.Ug (s • Z) (S.ι u))‖ := norm_sub_le _ _
      _ = 2 * ‖(S.ι.restrictScalars ℝ) u‖ := by
        rw [norm_globalRep_apply, norm_globalRep_apply, S.norm_Ug_apply,
          LinearMap.coe_restrictScalars]
        ring
  refine ContinuousLinearMap.ext fun x => ?_
  refine S.ext_ι (f := globalRep b S (g * R.exp Z)) (g := globalRep b S g * S.Ug Z)
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (fun w => ?_) x
  have h1 := eq_zero_of_hasDerivAt_op_global S.R_pos.le S.bound D hD hD0 (by norm_num) hM 1
    ⟨zero_le_one, le_rfl⟩ w
  simp only [D, sub_eq_zero, one_smul] at h1
  rw [mul_apply_eq_comp]
  exact h1

theorem globalRep_one : globalRep b S 1 = 1 := by
  have h := globalRep_compact b S 1
  rwa [OneMemClass.coe_one, map_one] at h

/-- **Multiplicativity** of `globalRep`. -/
theorem globalRep_mul (hGK : R.IsGKModule ρ π)
    (hι : S.ι = FormCompletion.embed b.toInnerProductCore) (hop : S.op = lieOp R π)
    (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X)
    (g h : G) : globalRep b S (g * h) = globalRep b S g * globalRep b S h := by
  have e : g * h = g * R.exp (polarPart R h : R.lieAlgebra) * (compactPart R h : G) := by
    rw [mul_assoc, exp_polarPart_mul]
  rw [e, globalRep_mul_compact, globalRep_mul_exp b S hGK hι hop hbr, mul_assoc]
  rfl

/-- `globalRep (exp X) = Ug X` for every `X ∈ 𝔤`. -/
theorem globalRep_exp (hGK : R.IsGKModule ρ π)
    (hι : S.ι = FormCompletion.embed b.toInnerProductCore) (hop : S.op = lieOp R π)
    (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X)
    (X : R.lieAlgebra) : globalRep b S (R.exp X) = S.Ug X := by
  have h := globalRep_mul_exp b S hGK hι hop hbr 1 X
  rwa [one_mul, globalRep_one, one_mul] at h

/-- The globalization as a monoid homomorphism `G →* (H →L[ℂ] H)`. -/
def globalHom (hGK : R.IsGKModule ρ π)
    (hι : S.ι = FormCompletion.embed b.toInnerProductCore) (hop : S.op = lieOp R π)
    (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X) :
    G →* (FormCompletion.Completion b.toInnerProductCore →L[ℂ]
      FormCompletion.Completion b.toInnerProductCore) where
  toFun := globalRep b S
  map_one' := globalRep_one b S
  map_mul' := globalRep_mul b S hGK hι hop hbr

theorem globalHom_apply (hGK : R.IsGKModule ρ π)
    (hι : S.ι = FormCompletion.embed b.toInnerProductCore) (hop : S.op = lieOp R π)
    (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X)
    (g : G) : globalHom b S hGK hι hop hbr g = globalRep b S g :=
  rfl

end UnitaryCompletion

end Langlands.RealReductive
