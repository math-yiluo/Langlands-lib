import Langlands.HarmonicAnalysis.Distribution.NormalizedOpenChartDistribution
import Langlands.Representation.Archimedean.NilpotentEulerAnnihilation

/-!
# Local Euler annihilation on open Lie-algebra domains

Infinitesimal adjoint invariance on an open domain suffices for the
normal Euler calculation in a chart contained in that domain.
-/

noncomputable section

open Filter Module Polynomial Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology
open Langlands.Algebra Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {A : Opens E}

local notation "𝔤" => GroupLieAlgebra I G
local notation "Distr" => 𝓓'(A, ℂ)
local notation "Euler" => LinearMap.restrictScalars ℝ (eulerDistributionAction (Ω := A))

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- The common kernel of the infinitesimal adjoint derivatives on
distributions on an open Lie-algebra domain. -/
def lieAdjointInvariantDistributionsOn (A : Opens E) : Submodule ℂ 𝓓'(A, ℂ) :=
  ⨅ z : E, LinearMap.ker (linearFieldDistributionAction (continuousLieAdjoint (G := G) I z))

omit [CompleteSpace E] [I.Boundaryless] [T2Space G] [LieGroup I ∞ G] in
theorem mem_lieAdjointInvariantDistributionsOn_iff (D : Distr) :
    D ∈ lieAdjointInvariantDistributionsOn (G := G) I A ↔
      ∀ z : E, linearFieldDistributionAction (continuousLieAdjoint (G := G) I z) D = 0 := by
  simp only [lieAdjointInvariantDistributionsOn, Submodule.mem_iInf, LinearMap.mem_ker]

omit [CompleteSpace E] [I.Boundaryless] [T2Space G] [LieGroup I ∞ G] in
theorem euler_mem_lieAdjointInvariantDistributionsOn {D : Distr}
    (hD : D ∈ lieAdjointInvariantDistributionsOn (G := G) I A) :
    eulerDistributionAction D ∈ lieAdjointInvariantDistributionsOn (G := G) I A := by
  rw [mem_lieAdjointInvariantDistributionsOn_iff] at hD ⊢
  intro z
  let Z := continuousLieAdjoint (G := G) I z
  have h := commute_linearFieldDistributionAction (Ω := A) (Commute.one_right Z)
  change linearFieldDistributionAction Z (eulerDistributionAction D) = 0
  rw [show linearFieldDistributionAction Z (eulerDistributionAction D) =
    eulerDistributionAction (linearFieldDistributionAction Z D) from LinearMap.congr_fun h.eq D,
    show linearFieldDistributionAction Z D = 0 from hD z, map_zero]

omit [I.Boundaryless] [T2Space G] in
private theorem divergenceTest_nilpotentNormalField {x : 𝔤}
    (d : NilpotentNormalEulerData x) {P W : Submodule ℝ E}
    (hW : (W : Submodule ℝ 𝔤) = d.normal) {U : Opens P} {V : Opens W}
    (f : 𝓓(productTestDomain U V, ℝ)) :
    vectorFieldDivergenceTest (nilpotentNormalEulerField I d hW P).contDiff.contDiffOn f =
      shiftedNormalEulerTest (nilpotentNormalDilationCLM I d hW)
        (LinearMap.trace ℝ d.normal d.dilation) f := by
  let N := nilpotentNormalEulerField I d hW P
  let C := nilpotentNormalDilationCLM I d hW
  have hN : N.toLinearMap = LinearMap.prodMap (0 : End ℝ P) C.toLinearMap := rfl
  have hC : LinearMap.trace ℝ W C.toLinearMap = LinearMap.trace ℝ d.normal d.dilation :=
    LinearMap.trace_conj' d.dilation (LinearEquiv.ofEq W d.normal hW).symm
  ext p
  rw [vectorFieldDivergenceTest_apply, shiftedNormalEulerTest_apply]
  change -(fderiv ℝ f p (0, C p.2) + f p * vectorFieldDivergence N p) =
    -fderiv ℝ f p (0, C p.2) - LinearMap.trace ℝ d.normal d.dilation * f p
  rw [vectorFieldDivergence_linear, hN, LinearMap.trace_prodMap', map_zero, zero_add, hC]
  ring

private theorem normalizedOpenAdjointChart_euler {x : 𝔤} (d : NilpotentNormalEulerData x)
    {P W : Submodule ℝ E} (hW : (W : Submodule ℝ 𝔤) = d.normal)
    {e : OpenPartialHomeomorph (P × W) E}
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (heq : EqOn (adjointNormalSlice (G := G) I x P W) e e.source)
    (L : (P × W) ≃L[ℝ] E) {U : Opens P} {V : Opens W}
    (hΩ : productTestDomain U V ≤ chartSource e) (hA : e.target ⊆ A)
    (D : Distr) (hD : D ∈ lieAdjointInvariantDistributionsOn (G := G) I A)
    (f : 𝓓(productTestDomain U V, ℝ)) :
    jacobianNormalizedOpenChartDistribution he hei L hΩ hA (eulerDistributionAction D) f =
      jacobianNormalizedOpenChartDistribution he hei L hΩ hA D
        (shiftedNormalEulerTest (nilpotentNormalDilationCLM I d hW)
          (LinearMap.trace ℝ d.normal d.dilation) f) := by
  let Ω := productTestDomain U V
  let b := Module.finBasis ℝ E
  let N := nilpotentNormalEulerField I d hW P
  let C := chartVectorField e id
  let M := adjointSliceCartan (G := G) I d.cartan P W
  let Z (i : Fin (finrank ℝ E)) := continuousLieAdjoint (G := G) I (b i)
  let Y (i : Fin (finrank ℝ E)) := chartVectorField e (Z i)
  let β (i : Fin (finrank ℝ E)) (p : P × W) := b.coord i (M p)
  let hC : ContDiffOn ℝ ∞ C Ω :=
    (contDiffOn_chartVectorField he hei contDiff_id.contDiffOn).mono hΩ
  let hN : ContDiffOn ℝ ∞ N Ω := N.contDiff.contDiffOn
  have hY (i : Fin (finrank ℝ E)) : ContDiffOn ℝ ∞ (Y i) Ω :=
    (contDiffOn_chartVectorField he hei (Z i).contDiff.contDiffOn).mono hΩ
  have hβ (i : Fin (finrank ℝ E)) : ContDiffOn ℝ ∞ (β i) Ω :=
    ((b.coord i).toContinuousLinearMap.contDiff.comp
      (contDiff_adjointSliceCartan (G := G) I d.cartan P W)).contDiffOn
  have hsum : ∀ p ∈ Ω, (C - N) p = ∑ i, β i p • Y i p := by
    intro p hp
    let K := fderiv ℝ e.symm (e p)
    let B := (ContinuousLinearMap.apply ℝ E (e p)).comp (continuousLieAdjoint (G := G) I)
    have h := fderiv_chart_symm_apply_fderiv he hei (hΩ hp) (N p)
    rw [fderiv_adjointNormalSlice_normalEuler I d hW he heq (hΩ hp), map_sub] at h
    change C p - K (B (M p)) = N p at h
    have hM : ∑ i, β i p • b i = M p := b.sum_repr (M p)
    change C p - N p = _
    have hCN : C p - N p = K (B (M p)) :=
      sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
    rw [hCN, ← hM, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]; rfl
  let T := jacobianNormalizedOpenChartDistribution he hei L hΩ hA D
  have hT (i : Fin (finrank ℝ E)) (g : 𝓓(Ω, ℝ)) :
      T (vectorFieldDivergenceTest (hY i) g) = 0 := by
    have h := DFunLike.congr_fun
      (jacobianNormalizedOpenChartDistribution_comp_vectorFieldDivergenceTest he hei L
        hΩ hA D (Z i).contDiff) g
    change T (vectorFieldDivergenceTest (hY i) g) =
      jacobianNormalizedOpenChartDistribution he hei L hΩ hA
        (linearFieldDistributionAction (Z i) D) g at h
    rw [(mem_lieAdjointInvariantDistributionsOn_iff I D).mp hD (b i)] at h
    exact h
  have hz := eval_vectorFieldDivergenceTest_eq_zero_of_weighted hY hβ (hC.sub hN) hsum T hT f
  rw [vectorFieldDivergenceTest_sub hC hN, sub_apply, map_sub, sub_eq_zero] at hz
  have htransport := DFunLike.congr_fun
    (jacobianNormalizedOpenChartDistribution_comp_vectorFieldDivergenceTest he hei L
      hΩ hA D contDiff_id) f
  change T (vectorFieldDivergenceTest hC f) = _ at htransport
  calc
    _ = T (vectorFieldDivergenceTest hC f) := htransport.symm
    _ = T (vectorFieldDivergenceTest hN f) := hz
    _ = _ := congrArg T (divergenceTest_nilpotentNormalField I d hW f)

theorem normalizedOpenAdjointChart_aeval_euler {x : 𝔤} (d : NilpotentNormalEulerData x)
    {P W : Submodule ℝ E} (hW : (W : Submodule ℝ 𝔤) = d.normal)
    {e : OpenPartialHomeomorph (P × W) E}
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (heq : EqOn (adjointNormalSlice (G := G) I x P W) e e.source)
    (L : (P × W) ≃L[ℝ] E) {U : Opens P} {V : Opens W}
    (hΩ : productTestDomain U V ≤ chartSource e) (hA : e.target ⊆ A)
    (D : Distr) (hD : D ∈ lieAdjointInvariantDistributionsOn (G := G) I A)
    (q : ℝ[X]) (f : 𝓓(productTestDomain U V, ℝ)) :
    jacobianNormalizedOpenChartDistribution he hei L hΩ hA (aeval Euler q D) f =
      jacobianNormalizedOpenChartDistribution he hei L hΩ hA D
        (aeval (shiftedNormalEulerTest (nilpotentNormalDilationCLM I d hW)
          (LinearMap.trace ℝ d.normal d.dilation)) q f) := by
  let Ω := productTestDomain U V
  let S : End ℝ 𝓓(Ω, ℝ) :=
    shiftedNormalEulerTest (nilpotentNormalDilationCLM I d hW)
      (LinearMap.trace ℝ d.normal d.dilation)
  let T (D' : Distr) := jacobianNormalizedOpenChartDistribution he hei L hΩ hA D'
  have hp (n : ℕ) (D' : Distr) (hD' : D' ∈ lieAdjointInvariantDistributionsOn (G := G) I A)
      (g : 𝓓(Ω, ℝ)) : T ((Euler ^ n) D') g = T D' ((S ^ n) g) := by
    induction n generalizing D' with
    | zero => simp only [pow_zero, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ Euler, Module.End.mul_apply]
      change T ((Euler ^ n) (eulerDistributionAction D')) g = _
      rw [ih _ (euler_mem_lieAdjointInvariantDistributionsOn I hD'), pow_succ' S, Module.End.mul_apply]
      exact normalizedOpenAdjointChart_euler I d hW he hei heq L hΩ hA D' hD' _
  let R : Distr →ₗ[ℝ] 𝓓'(Ω, ℂ) :=
    { toFun := T
      map_add' := fun _ _ => by apply DFunLike.ext; intro g; rfl
      map_smul' := fun _ _ => by apply DFunLike.ext; intro g; rfl }
  change R (aeval Euler q D) f = (R D) (aeval S q f)
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, sum_apply, smul_apply]
  exact Finset.sum_congr rfl fun n _ => congrArg (q.coeff n • ·) (hp n D hD f)

/-- In a fixed neighborhood of an adjoint-nilpotent point in the ambient
open domain, every invariant distribution supported in the corresponding
nilpotent rank bound has a monic Euler annihilator with real roots below
negative half the dimension. -/
theorem exists_local_nilpotentEulerAnnihilationOn
    [Nontrivial E] [LieAlgebra.IsKilling ℝ 𝔤]
    {x : 𝔤} (hx : IsNilpotent (LieAlgebra.ad ℝ 𝔤 x)) (hxA : x ∈ A) :
    ∃ B : Opens E, x ∈ B ∧ B ≤ A ∧
      ∀ D : Distr, D ∈ lieAdjointInvariantDistributionsOn (G := G) I A →
        Distribution.IsVanishingOn D
          (adjointNilpotentRankSet (L := 𝔤) (finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range))ᶜ →
        ∃ q : ℝ[X], q.Monic ∧
          (∀ z : ℂ, q.eval₂ Complex.ofRealHom z = 0 →
            z = (z.re : ℂ) ∧ z.re < -(finrank ℝ E : ℝ) / 2) ∧
          Distribution.IsVanishingOn (aeval Euler q D) B := by
  obtain ⟨d⟩ := nilpotentNormalEulerData_nonempty x hx
  let W : Submodule ℝ E := d.normal
  let A₀ : E →ₗ[ℝ] E := LieAlgebra.ad ℝ 𝔤 x
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl A₀.ker
  obtain ⟨e, U, V, hU, hV, hΩ, heq, hiso⟩ := exists_nilpotentAdjointSlice_chart I d hx hP
  let e₀ := e.toOpenPartialHomeomorph
  let e₁ := (e₀.symm.restrOpen (A : Set E) A.isOpen).symm
  have heA : e₁.target ⊆ A := inter_subset_right
  have hs : e₁.source ⊆ e₀.source := inter_subset_left
  have he : ContDiffOn ℝ ∞ e₁ e₁.source := e.contMDiffOn_toFun.contDiffOn.mono hs
  have hei : ContDiffOn ℝ ∞ e₁.symm e₁.target :=
    e.contMDiffOn_invFun.contDiffOn.mono inter_subset_left
  have heq' : EqOn (adjointNormalSlice (G := G) I x P W) e₁ e₁.source :=
    heq.mono hs
  let L := adjointNormalSliceLinearEquiv I hP (W := W) d.isCompl_normal
  have hzero : (0 : P × W) ∈ productTestDomain U V := ⟨hU, hV⟩
  have he0 : e₁ (0 : P × W) = x :=
    (heq (hΩ hzero)).symm.trans (adjointNormalSlice_zero (G := G) I x P W)
  have hzero' : (0 : P × W) ∈ e₁.source :=
    ⟨hΩ hzero, show e₁ (0 : P × W) ∈ A by rwa [he0]⟩
  obtain ⟨u, v, hu, hpu, hv, hpv, hprod⟩ := mem_nhds_prod_iff'.mp
    (inter_mem (e₁.open_source.mem_nhds hzero')
      ((productTestDomain U V).isOpen.mem_nhds hzero))
  let U₁ : Opens P := ⟨u, hu⟩
  let V₁ : Opens W := ⟨v, hv⟩
  have hΩ₁ : productTestDomain U₁ V₁ ≤ chartSource e₁ := hprod.trans inter_subset_left
  have hle : productTestDomain U₁ V₁ ≤ productTestDomain U V := hprod.trans inter_subset_right
  obtain ⟨U₀, V₀, K, hp, hK₀, hK⟩ := exists_productTestDomain_subset_compact
    (p := (0 : P × W)) (show (0 : P × W) ∈ productTestDomain U₁ V₁ from ⟨hpu, hpv⟩)
  have hsmall : productTestDomain U₀ V₀ ≤ productTestDomain U₁ V₁ := hK₀.trans hK
  have hsub : productTestDomain U₀ V₀ ≤ chartSource e₁ := hsmall.trans hΩ₁
  let B : Opens E := ⟨e₁ '' (productTestDomain U₀ V₀ : Set (P × W)),
    (e₁.isOpen_image_iff_of_subset_source hsub).mpr (productTestDomain U₀ V₀).isOpen⟩
  have hBA : B ≤ A := by
    rintro y ⟨p, hp', rfl⟩
    exact heA (e₁.map_source (hsub hp'))
  refine ⟨B, ⟨0, hp, he0⟩, hBA, ?_⟩
  intro D hD hsupport
  let T := jacobianNormalizedOpenChartDistribution he hei L hΩ₁ heA D
  have hT : Distribution.IsVanishingOn T {p : P × W | p.2 ≠ 0} := by
    apply isVanishingOn_jacobianNormalizedOpenChartDistribution he hei L hΩ₁ heA D hsupport
    rintro y ⟨p, hp, rfl⟩
    exact fun hy => hp.1 ((hiso p (hle hp.2)).mp hy)
  let C := nilpotentNormalDilationCLM I d (W := W) rfl
  let b := LinearMap.trace ℝ d.normal d.dilation
  let eW := LinearEquiv.ofEq W d.normal rfl
  let c := d.basis.map eW.symm
  have hc (i : Fin (finrank ℝ d.normal)) : C (c i) = d.weight i • c i := by
    change eW.symm (d.dilation (eW (eW.symm (d.basis i)))) = d.weight i • eW.symm (d.basis i)
    rw [eW.apply_symm_apply, d.dilation_basis_eq, map_smul]
  let n := smoothDistributionCompactOrder T hK + 1
  let q := normalEulerPolynomial d.weight b n
  refine ⟨q, normalEulerPolynomial_monic _ _ _, ?_, ?_⟩
  · intro z hz
    have h := normalEulerPolynomial_root_real_le d.weight b n (fun i => (d.weight_pos i).le) hz
    let : Nontrivial 𝔤 := inferInstanceAs (Nontrivial E)
    have hb : (finrank ℝ E : ℝ) / 2 < b := d.half_finrank_lt_trace_dilation hx
    exact ⟨h.1, h.2.trans_lt (by linarith)⟩
  · apply isVanishingOn_image_of_jacobianNormalizedOpenChartDistribution_eq_zero he hei L hsub heA
    rw [← jacobianNormalizedOpenChartDistribution_mono he hei L hΩ₁ heA hsmall]
    apply DFunLike.ext
    intro f
    let g : 𝓓(productTestDomain U₁ V₁, ℝ) := TestFunction.monoCLM ℝ f
    have hg : (g : P × W → ℝ) = f := by
      dsimp only [g]
      rw [TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl, hsmall⟩]
    have hgK : tsupport g ⊆ K := by rw [hg]; exact f.tsupport_subset.trans hK₀
    change jacobianNormalizedOpenChartDistribution he hei L hΩ₁ heA (aeval Euler q D) g = 0
    rw [normalizedOpenAdjointChart_aeval_euler I d (W := W) rfl he hei heq' L hΩ₁ heA D hD]
    exact eval_aeval_normalEulerPolynomial_eq_zero C b c d.weight hc T hT hK g hgK

end Langlands.Archimedean
