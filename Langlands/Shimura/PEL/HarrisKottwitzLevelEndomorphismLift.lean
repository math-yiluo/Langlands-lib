import Langlands.Shimura.PEL.HarrisKottwitzSummandLevelAction

/-! # Lifting the endomorphisms of a finite level module to its Hilbert summand -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.HarishChandraSchwartz
open LevelHecke

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Ga" => AdelicGroupPoints ℚ G
local notation "Gf" => (s).FiniteAdelicPoints
local notation "Z" => Subgroup.center ((s).Points ℝ)
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)

local instance levelLiftFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance levelLiftFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

variable {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (T : D.AutomorphicTensorFactors C J.toForms)

local notation "π[" χ "]" => twist (finiteScaleTwistCharacter s χ)⁻¹ T.finiteAction
local notation "U[" χ "," K "]" => fixedVectors π[χ] (CompactOpenLevel.subgroup K)
local notation "B[" mf "," χ "," K "," a "]" =>
  D.harrisFiniteIntegratedAction hG mf χ (toSchwartzBruhat K a)

/-- The finite operator associated with a level Hecke test, restricted to an
invariant Hilbert summand. -/
def harrisSummandLevelOperator
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (mf : Measure Gf) [mf.IsHaarMeasure] (a : LevelHeckeAlgebra ℂ K.subgroup)
    (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ g : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG g x ∈ V) :
    V →L[ℂ] V :=
  (B[mf, χ, K, a].comp V.subtypeL).codRestrict V fun x =>
    D.harrisFiniteIntegratedAction_mem_of_invariant hG mf χ (toSchwartzBruhat K a)
      V hVc (fun _ y hy => hVi _ y hy) x.val x.prop

omit [IsScalarTower E F A] in
@[simp] theorem harrisSummandLevelOperator_coe
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (mf : Measure Gf) [mf.IsHaarMeasure] (a : LevelHeckeAlgebra ℂ K.subgroup)
    (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ g : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG g x ∈ V) (x : V) :
    (D.harrisSummandLevelOperator K χ mf a hVc hVi x).val = B[mf, χ, K, a] x.val := rfl

set_option maxHeartbeats 6500000 in
/-- Bounded operators that factor through level averaging on a summand
are determined there by their values on the pure tensors at that level. -/
theorem AutomorphicTensorFactors.eqOn_summand_of_levelTensor
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (hK₀ : IsCompact (K₀ : Set Ga)) (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (S R : L₂ →L[ℂ] L₂)
    (hSP : ∀ x ∈ V, S (D.harrisFiniteLevelAverage hG K x) = S x)
    (hRP : ∀ x ∈ V, R (D.harrisFiniteLevelAverage hG K x) = R x)
    (hSR : ∀ (u : T.archimedean) (v : U[χ, K]),
      S (T.levelFixedTensorMap D C K χ (u ⊗ₜ[ℂ] v)) =
        R (T.levelFixedTensorMap D C K χ (u ⊗ₜ[ℂ] v))) :
    Set.EqOn S R (V : Set L₂) := by
  let P := D.harrisFiniteLevelAverage hG K
  let M := T.levelFixedTensorMap D C K χ
  have he : S.toLinearMap.comp M = R.toLinearMap.comp M := TensorProduct.ext' hSR
  intro x hx
  have hPx : P x ∈ V :=
    D.harrisFiniteLevelAverage_mem_of_invariant hG K V hVc (fun _ y hy => hVi _ y hy) x hx
  have hh := T.eqOn_levelFixed_of_comp_tensor D C K χ hK₀ hVc hVi S R he hPx
    (fun k => D.harrisFiniteLevelAverage_mem_fixed hG K k x)
  exact (hSP x hx).symm.trans (hh.trans (hRP x hx))

set_option maxHeartbeats 8500000 in
/-- With zero finite level space, all finite level Hecke operators vanish on
the Hilbert summand. -/
theorem AutomorphicTensorFactors.summandLevelOperator_eq_zero
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (mf : Measure Gf) [mf.IsHaarMeasure] [mf.IsMulRightInvariant]
    (hK₀ : IsCompact (K₀ : Set Ga)) (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (hU : U[χ, K] = ⊥) (a : LevelHeckeAlgebra ℂ K.subgroup) :
    D.harrisSummandLevelOperator K χ mf a hVc hVi = 0 := by
  let Bₐ := B[mf, χ, K, a]
  let φ := toSchwartzBruhat K a
  have hφ : IsBiInvariant K.subgroup (φ : Gf → ℂ) := isBiInvariant_toComplexFunction a
  have hBP (x : L₂) (_ : x ∈ V) : Bₐ (D.harrisFiniteLevelAverage hG K x) = Bₐ x :=
    D.harrisFiniteIntegratedAction_comp_levelAverage hG K mf χ φ hφ x
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change Bₐ x.val = (0 : L₂ →L[ℂ] L₂) x.val
  apply T.eqOn_summand_of_levelTensor D C K χ hK₀ hVc hVi Bₐ 0 hBP (fun _ _ => rfl) _ x.prop
  intro u v
  have hv : v.val ∈ (⊥ : Submodule ℂ T.finite) := hU ▸ v.prop
  have hv' : v = 0 := Subtype.ext (by simpa using hv)
  rw [hv', TensorProduct.tmul_zero, map_zero, map_zero, zero_apply]

set_option maxHeartbeats 18000000 in
/-- The action of the finite Hecke algebra on a summand factors through a
multiplicative linear lift of the endomorphisms of its nonzero level module. -/
theorem AutomorphicTensorFactors.exists_levelEndomorphismLift
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (mf : Measure Gf) [mf.IsHaarMeasure] [mf.IsMulRightInvariant]
    (hmf : mf (K.subgroup : Set Gf) = 1)
    (hK₀ : IsCompact (K₀ : Set Ga)) (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (hU : U[χ, K] ≠ ⊥) :
    let M := LevelHeckeAlgebra ℂ K.subgroup
    let U₀ := U[χ, K]
    let p : M →ₐ[ℂ] Module.End ℂ U₀ := Algebra.lsmul ℂ ℂ U₀
    ∃ L : Module.End ℂ U₀ →ₗ[ℂ] (V →L[ℂ] V),
      (∀ a, L (p a) = D.harrisSummandLevelOperator K χ mf a hVc hVi) ∧
      ∀ r t, L (r * t) = L r * L t := by
  let M := LevelHeckeAlgebra ℂ K.subgroup
  let U₀ := U[χ, K]
  let p : M →ₐ[ℂ] Module.End ℂ U₀ := Algebra.lsmul ℂ ℂ U₀
  let π := π[χ]
  have hπ := T.finiteScaleTwist_isAdmissible D C χ
  have hπi : π.IsIrreducible :=
    (isIrreducible_twist_iff (finiteScaleTwistCharacter s χ)⁻¹ T.finiteAction).mpr
      T.finiteIrreducible
  let : Module.Finite ℂ U₀ := hπ.2 K.openSubgroup
  let : IsSimpleModule M U₀ := (fixedIrreducibleLevelHecke.{0, 0} (k := ℂ) K).1 π hπ.1 hπi hU
  have hp : Function.Surjective p := surjective_action_of_simple_of_isAlgClosed
  choose sectionP hsectionP using hp
  let Q := D.harrisFiniteLevelAverage hG K
  let B₀ (a : M) := B[mf, χ, K, a]
  let liftOp (r : Module.End ℂ U₀) := D.harrisSummandLevelOperator K χ mf (sectionP r) hVc hVi
  let T₀ := T.levelFixedTensorMap D C K χ
  have hP (a : M) (x : L₂) : B₀ a (Q x) = B₀ a x :=
    D.harrisFiniteIntegratedAction_comp_levelAverage hG K mf χ (toSchwartzBruhat K a)
      (isBiInvariant_toComplexFunction a) x
  have hT (a : M) (u : T.archimedean) (v : U₀) :
      B₀ a (T₀ (u ⊗ₜ[ℂ] v)) = T₀ (u ⊗ₜ[ℂ] p a v) :=
    LinearMap.congr_fun (T.levelFixedTensorMap_hecke D C K χ mf hmf a) (u ⊗ₜ[ℂ] v)
  have hT' (r : Module.End ℂ U₀) (u : T.archimedean) (v : U₀) :
      B₀ (sectionP r) (T₀ (u ⊗ₜ[ℂ] v)) = T₀ (u ⊗ₜ[ℂ] r v) := by
    rw [hT, hsectionP]
  have hadd (r t : Module.End ℂ U₀) : liftOp (r + t) = liftOp r + liftOp t := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change B₀ (sectionP (r + t)) x.val = (B₀ (sectionP r) + B₀ (sectionP t)) x.val
    refine T.eqOn_summand_of_levelTensor D C K χ hK₀ hVc hVi _ _
      (fun y _ => hP _ y) (fun y _ => ?_) (fun u v => ?_) x.prop
    · change B₀ (sectionP r) (Q y) + B₀ (sectionP t) (Q y) =
        B₀ (sectionP r) y + B₀ (sectionP t) y
      rw [hP, hP]
    · change B₀ (sectionP (r + t)) (T₀ (u ⊗ₜ[ℂ] v)) =
        B₀ (sectionP r) (T₀ (u ⊗ₜ[ℂ] v)) + B₀ (sectionP t) (T₀ (u ⊗ₜ[ℂ] v))
      let j : U₀ →ₗ[ℂ] L₂ := T₀.comp (TensorProduct.mk ℂ T.archimedean U₀ u)
      exact (hT' (r + t) u v).trans ((j.map_add (r v) (t v)).trans
        (congrArg₂ (· + ·) (hT' r u v).symm (hT' t u v).symm))
  have hsmul (c : ℂ) (r : Module.End ℂ U₀) : liftOp (c • r) = c • liftOp r := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change B₀ (sectionP (c • r)) x.val = (c • B₀ (sectionP r)) x.val
    refine T.eqOn_summand_of_levelTensor D C K χ hK₀ hVc hVi _ _
      (fun y _ => hP _ y) (fun y _ => ?_) (fun u v => ?_) x.prop
    · change c • B₀ (sectionP r) (Q y) = c • B₀ (sectionP r) y
      rw [hP]
    · change B₀ (sectionP (c • r)) (T₀ (u ⊗ₜ[ℂ] v)) = c • B₀ (sectionP r) (T₀ (u ⊗ₜ[ℂ] v))
      let j : U₀ →ₗ[ℂ] L₂ := T₀.comp (TensorProduct.mk ℂ T.archimedean U₀ u)
      exact (hT' (c • r) u v).trans ((j.map_smul c (r v)).trans
        (congrArg (fun y : L₂ => c • y) (hT' r u v).symm))
  refine ⟨{ toFun := liftOp, map_add' := hadd, map_smul' := hsmul }, ?_, ?_⟩
  · intro a
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change B₀ (sectionP (p a)) x.val = B₀ a x.val
    refine T.eqOn_summand_of_levelTensor D C K χ hK₀ hVc hVi _ _
      (fun y _ => hP _ y) (fun y _ => hP a y) (fun u v => ?_) x.prop
    exact (hT' (p a) u v).trans (hT a u v).symm
  · intro r t
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change B₀ (sectionP (r * t)) x.val = (B₀ (sectionP r) * B₀ (sectionP t)) x.val
    refine T.eqOn_summand_of_levelTensor D C K χ hK₀ hVc hVi _ _
      (fun y _ => hP _ y) (fun y _ => ?_) (fun u v => ?_) x.prop
    · change B₀ (sectionP r) (B₀ (sectionP t) (Q y)) = B₀ (sectionP r) (B₀ (sectionP t) y)
      rw [hP]
    · change B₀ (sectionP (r * t)) (T₀ (u ⊗ₜ[ℂ] v)) =
        B₀ (sectionP r) (B₀ (sectionP t) (T₀ (u ⊗ₜ[ℂ] v)))
      exact (hT' (r * t) u v).trans ((hT' r u (t v)).symm.trans
        (congrArg (B₀ (sectionP r)) (hT' t u v).symm))

end Langlands.Shimura.CentralSimpleUnitaryData
