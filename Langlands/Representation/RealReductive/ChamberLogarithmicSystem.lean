import Langlands.Representation.RealReductive.ChamberSplitJets

/-! # The real chamber system in logarithmic coordinates -/

noncomputable section

set_option autoImplicit false

universe u v w x

open scoped ContDiff Manifold

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local instance chamberLogNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance chamberLogNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance chamberLogExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

variable (hP : P.IsMinimal) {I : Type w} [Fintype I] (e : Module.Basis I ℝ P.centralSplitRange)

local notation "Δ" => P.simpleRestrictedRoots
local notation "Axes" => I ⊕ Δ

/-- The central coordinates and the negatives of the simple-root values. -/
def chamberLogarithmicCoordinates : P.splitPart ≃ₗ[ℝ] (Axes → ℝ) :=
  ((P.splitSimpleRootCoordinates hP).trans
      (LinearEquiv.prodCongr e.equivFun (LinearEquiv.neg ℝ))).trans
    (LinearEquiv.sumPiEquivProdPi ℝ I Δ (fun _ => ℝ)).symm

local notation "L" => (P.chamberLogarithmicCoordinates hP e)

@[simp] theorem chamberLogarithmicCoordinates_inr (H : P.splitPart) (j : Δ) :
    L H (Sum.inr j) = -(j : Module.Dual ℝ P.splitPart) H := by
  change -((P.splitSimpleRootCoordinates hP H).2 j) = _
  rw [P.splitSimpleRootCoordinates_snd_apply]

theorem mem_openPositiveChamber_iff_chamberLogarithmicCoordinates (H : P.splitPart) :
    H ∈ P.openPositiveChamber ↔ ∀ j : Δ, L H (Sum.inr j) < 0 := by
  simp only [P.mem_openPositiveChamber_iff_simpleRestrictedRoots,
    P.chamberLogarithmicCoordinates_inr, neg_lt_zero]

theorem simpleRootExponential_chamberLogarithmicCoordinates_symm (x : Axes → ℝ) :
    P.simpleRootExponential ((LinearEquiv.symm L) x) =
      fun j : Δ => (Real.exp (x (Sum.inr j)) : ℂ) := by
  funext j
  rw [simpleRootExponential, ← P.chamberLogarithmicCoordinates_inr hP e,
    LinearEquiv.apply_symm_apply]

variable {f : G → ℂ} (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)

theorem contDiff_chamberSplitJet {K : Type*} (b : Module.Basis K ℝ P.splitPart)
    (a : K →₀ ℕ) (w : compactTranslateSpace R f) :
    ContDiff ℝ ∞ (P.chamberSplitJet hf b a w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro H
  let q := R.smoothScalarRightEnveloping (P.chamberSplitLift b (MvPolynomial.monomial a 1))
    (compactTranslateSmoothInclusion hf w)
  let V (T : P.splitPart) := P.splitLieMap (T - H)
  have h := R.contMDiffAt_iff_contDiffAt_mul_exp.mp (q.2 (P.splitPartExp H : G))
  have hV : ContDiff ℝ ∞ V :=
    (P.splitLieMap.toContinuousLinearMap.contDiff).comp (contDiff_id.sub contDiff_const)
  have hcomp := ContDiffAt.comp H (by simpa only [V, sub_self, map_zero] using h) hV.contDiffAt
  convert hcomp using 1
  funext T
  change (q : G → ℂ) (P.splitPartExp T : G) =
    (q : G → ℂ) ((P.splitPartExp H : G) * R.exp (P.splitLieMap (T - H)))
  change (q : G → ℂ) (P.splitPartExp T : G) =
    (q : G → ℂ) ((P.splitPartExp H : G) * (P.splitPartExp (T - H) : G))
  have hsum : H + (T - H) = T := by abel
  rw [← Subgroup.coe_mul, ← P.splitPartExp_add, hsum]

variable {J : Type x} [Fintype J] (c : Module.Basis J ℂ (compactTranslateSpace R f))

local notation "Idx[" N "]" => BoundedSplitMonomial Axes N × J
local notation "b" => Module.Basis.map (Pi.basisFun ℝ Axes) (LinearEquiv.symm L)

/-- The bounded split jets in central and simple-root logarithmic coordinates. -/
def chamberLogarithmicJets (N : ℕ) (x : Axes → ℝ) : Idx[N] → ℂ :=
  fun m => P.chamberSplitJet hf b m.1.1 (c m.2) ((LinearEquiv.symm L) x)

theorem contDiff_chamberLogarithmicJets (N : ℕ) :
    ContDiff ℝ ∞ (P.chamberLogarithmicJets hP e hf c N) := by
  refine contDiff_pi.mpr fun m => ?_
  exact (P.contDiff_chamberSplitJet hf b m.1.1 (c m.2)).comp
    (LinearEquiv.symm L).toLinearMap.toContinuousLinearMap.contDiff

private def matrixAction {K : Type*} [Fintype K] :
    (K → K → ℂ) →L[ℂ] (K → ℂ) →L[ℂ] K → ℂ := by
  classical
  let T : (K → K → ℂ) →ₗ[ℂ] (K → ℂ) →ₗ[ℂ] K → ℂ := Matrix.toLin'.toLinearMap
  exact (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap

private theorem matrixAction_apply {K : Type*} [Fintype K]
    (M : K → K → ℂ) (v : K → ℂ) (i : K) :
    matrixAction M v i = ∑ j, M i j * v j := by
  classical
  change Matrix.toLin' (Matrix.of M) v i = _
  rw [Matrix.toLin'_apply]
  rfl

/-- The real logarithmic derivative is determined by the matrices of a
first-order system with entries holomorphic in the simple-root exponentials
where the radial denominators are nonzero. -/
theorem exists_chamberLogarithmicJetSystem_on {V : Set (Δ → ℂ)}
    (hV : V ⊆ P.radialRootRegularDomain) (hR : R.IsInnerType)
    (hz : IsEnvelopingCenterFiniteFunction R f) :
    ∃ (N : ℕ) (A : Axes → (Δ → ℂ) → (Idx[N] → ℂ) →L[ℂ] Idx[N] → ℂ),
      (∀ i, DifferentiableOn ℂ (A i) V) ∧
      ∀ (x : Axes → ℝ), (∀ j : Δ, x (Sum.inr j) < 0) → ∀ v : Axes → ℝ,
        fderiv ℝ (P.chamberLogarithmicJets hP e hf c N) x v =
          ∑ i, v i • A i (fun j => (Real.exp (x (Sum.inr j)) : ℂ))
            (P.chamberLogarithmicJets hP e hf c N x) := by
  classical
  obtain ⟨N, M, hM⟩ := P.exists_chamberSplitJetSystem_on hf b c hV hP hR hz
  have hcoeff (i : Axes) (m n : Idx[N]) :
      ∃ a : (Δ → ℂ) → ℂ, DifferentiableOn ℂ a V ∧
        (M i m n).val = fun H => a (P.simpleRootExponential H.1) :=
    (M i m n).property
  choose coeff hcoeff hval using hcoeff
  let A (i : Axes) (z : Δ → ℂ) := matrixAction (fun m n => coeff i m n z)
  refine ⟨N, A, fun i => matrixAction.differentiable.comp_differentiableOn ?_, ?_⟩
  · exact differentiableOn_pi.mpr fun m => differentiableOn_pi.mpr (hcoeff i m)
  · intro x hx v
    let F := P.chamberLogarithmicJets hP e hf c N
    let H : {H : P.splitPart // H ∈ P.openPositiveChamber} :=
      ⟨(LinearEquiv.symm L) x,
        (P.mem_openPositiveChamber_iff_chamberLogarithmicCoordinates hP e _).mpr
          (by rwa [LinearEquiv.apply_symm_apply])⟩
    let z := P.simpleRootExponential H.1
    have hz' : z = fun j : Δ => (Real.exp (x (Sum.inr j)) : ℂ) :=
      P.simpleRootExponential_chamberLogarithmicCoordinates_symm hP e x
    have hsingle (i : Axes) :
        fderiv ℝ F x (Pi.single i 1) = A i z (F x) := by
      let p : Axes → ℝ := Pi.single i 1
      have hcurve : HasDerivAt (fun s : ℝ => x + s • p) p 0 := by
        apply hasDerivAt_pi.mpr
        intro k
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq, one_mul] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (p k)).const_add (x k)
      have hF := ((P.contDiff_chamberLogarithmicJets hP e hf c N).differentiable
        (by simp) x).hasFDerivAt
      have hF' : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • p) := by
        simpa only [zero_smul, add_zero] using hF
      have hc : HasDerivAt (fun s : ℝ => F (x + s • p)) (fderiv ℝ F x p) 0 := by
        change HasDerivAt (F ∘ (fun s : ℝ => x + s • p)) (fderiv ℝ F x p) 0
        exact hF'.comp_hasDerivAt 0 hcurve
      have hd : HasDerivAt (fun s : ℝ => F (x + s • p)) (A i z (F x)) 0 := by
        apply hasDerivAt_pi.mpr
        intro m
        have h := hM i m H
        simp only [A, matrixAction_apply]
        change HasDerivAt (fun s : ℝ => P.chamberSplitJet hf b m.1.1 (c m.2)
          ((LinearEquiv.symm L) (x + s • p))) (∑ n, coeff i m n z * _) 0
        simpa only [chamberLogarithmicJets, F, H, z, p, map_add, map_smul,
          Module.Basis.map_apply, Pi.basisFun_apply, hval i m _] using h
      exact hc.unique hd
    change fderiv ℝ F x v = ∑ i, v i • A i _ (F x)
    rw [← hz']
    conv_lhs => rw [← (Pi.basisFun ℝ Axes).sum_repr v, map_sum]
    simp only [Pi.basisFun_repr, Pi.basisFun_apply, map_smul, hsingle]

theorem exists_chamberLogarithmicJetSystem (hR : R.IsInnerType)
    (hz : IsEnvelopingCenterFiniteFunction R f) :
    ∃ (N : ℕ) (A : Axes → (Δ → ℂ) → (Idx[N] → ℂ) →L[ℂ] Idx[N] → ℂ),
      (∀ i, DifferentiableOn ℂ (A i) {z | ‖z‖ < 1}) ∧
      ∀ (x : Axes → ℝ), (∀ j : Δ, x (Sum.inr j) < 0) → ∀ v : Axes → ℝ,
        fderiv ℝ (P.chamberLogarithmicJets hP e hf c N) x v =
          ∑ i, v i • A i (fun j => (Real.exp (x (Sum.inr j)) : ℂ))
            (P.chamberLogarithmicJets hP e hf c N x) :=
  P.exists_chamberLogarithmicJetSystem_on hP e hf c
    P.unitPolydisc_subset_radialRootRegularDomain hR hz

end Langlands.RealReductive.ParabolicPair
