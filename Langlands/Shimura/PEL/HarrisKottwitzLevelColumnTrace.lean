import Langlands.Analysis.EndomorphismLiftTrace
import Langlands.Shimura.PEL.HarrisKottwitzLevelColumnExtension
import Langlands.Shimura.PEL.HarrisKottwitzSummandRealOperator

/-! # Trace factorization using a rank-one finite level projector -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Analysis.OperatorIdeals
  Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
  Langlands.GroupScheme Langlands.HarishChandraSchwartz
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
local notation "G₁" => normOne s
local notation "Z" => Subgroup.center ((s).Points ℝ)
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)

local instance columnTraceFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance columnTraceFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

variable {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (T : D.AutomorphicTensorFactors C J.toForms)

local notation "π[" χ "]" => twist (finiteScaleTwistCharacter s χ)⁻¹ T.finiteAction
local notation "U[" χ "," K "]" => fixedVectors π[χ] (CompactOpenLevel.subgroup K)
local notation "p[" χ "," K "]" =>
  Algebra.lsmul ℂ ℂ (U[χ, K]) (A := LevelHeckeAlgebra ℂ (CompactOpenLevel.subgroup K))

set_option maxHeartbeats 7200000 in
/-- Any finite Hecke representative of the rank-one projector onto `q`
has image in the closed column and fixes that column pointwise. -/
theorem AutomorphicTensorFactors.levelProjector_image
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (mf : Measure Gf) [mf.IsHaarMeasure] [mf.IsMulRightInvariant]
    (hmf : mf (K.subgroup : Set Gf) = 1)
    (hK₀ : IsCompact (K₀ : Set Ga)) (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (q : U[χ, K]) (l : Module.Dual ℂ (U[χ, K])) (hl : l q = 1)
    (a : LevelHeckeAlgebra ℂ K.subgroup) (ha : p[χ, K] a = l.smulRight q) :
    let W := T.hilbertColumn D C q.val
    let B₀ := D.harrisFiniteIntegratedAction hG mf χ (toSchwartzBruhat K a)
    (∀ x ∈ V, B₀ x ∈ W) ∧ ∀ x ∈ W, B₀ x = x := by
  let W := T.hilbertColumn D C q.val
  let col := T.archimedeanHilbertSlice q.val
  let T₀ := T.levelFixedTensorMap D C K χ
  let P := D.harrisFiniteLevelAverage hG K
  let b := D.harrisFiniteRightAction hG
  let φ := toSchwartzBruhat K a
  let B₀ := D.harrisFiniteIntegratedAction hG mf χ φ
  have hφ : IsBiInvariant K.subgroup (φ : Gf → ℂ) := isBiInvariant_toComplexFunction a
  have hT (u : T.archimedean) (v : U[χ, K]) :
      B₀ (T₀ (u ⊗ₜ[ℂ] v)) = T₀ (u ⊗ₜ[ℂ] (l v • q)) := by
    have h := LinearMap.congr_fun (T.levelFixedTensorMap_hecke D C K χ mf hmf a) (u ⊗ₜ[ℂ] v)
    change B₀ (T₀ (u ⊗ₜ[ℂ] v)) = T₀ (u ⊗ₜ[ℂ] (p[χ, K] a v)) at h
    rw [ha] at h
    exact h
  let contract : (T.archimedean ⊗[ℂ] U[χ, K]) →ₗ[ℂ] T.archimedean :=
    (TensorProduct.rid ℂ T.archimedean).toLinearMap ∘ₗ l.lTensor T.archimedean
  have hcomp : B₀.toLinearMap.comp T₀ = col.comp contract := by
    apply TensorProduct.ext'
    intro u v
    change B₀ (T₀ (u ⊗ₜ[ℂ] v)) = col (l v • u)
    rw [hT]
    exact congrArg (fun t => (T.realization t).val)
      (TensorProduct.smul_tmul (l v) u q.val).symm
  have hBW (x : L₂) (hx : x ∈ W) : B₀ x = x := by
    refine closure_minimal ?_ (isClosed_eq B₀.continuous continuous_id) hx
    rintro _ ⟨u, rfl⟩
    change B₀ (T₀ (u ⊗ₜ[ℂ] q)) = T₀ (u ⊗ₜ[ℂ] q)
    rw [hT, hl, one_smul]
  refine ⟨?_, hBW⟩
  intro x hx
  have hPx : P x ∈ V := D.harrisFiniteLevelAverage_mem_of_invariant hG K V hVc
    (fun _ y hy => hVi _ y hy) x hx
  let S : Set L₂ := {y | y ∈ V ⊓ canonicalL2FiniteSubmodule hG K₀ ∧ ∀ k : K.subgroup, b k.val y = y}
  have hPS : P x ∈ closure S := D.mem_closure_finiteSubmodule_levelFixed hG K K₀ hK₀
    V hVc hVi hPx (fun k => D.harrisFiniteLevelAverage_mem_fixed hG K k x)
  have him : B₀ '' S ⊆ W := by
    rintro _ ⟨y, ⟨hy, hyK⟩, rfl⟩
    obtain ⟨t, rfl⟩ := T.mem_range_levelFixedTensorMap D C K χ hy hyK
    apply subset_closure
    exact ⟨contract t, (LinearMap.congr_fun hcomp t).symm⟩
  have hBP : B₀ (P x) ∈ W := closure_minimal him (LinearMap.range col).isClosed_topologicalClosure
    (image_closure_subset_closure_image B₀.continuous (Set.mem_image_of_mem B₀ hPS))
  exact (D.harrisFiniteIntegratedAction_comp_levelAverage hG K mf χ φ hφ x) ▸ hBP

set_option maxHeartbeats 9700000 in
private theorem summandRankOneTrace {W : Submodule ℂ L₂} (hWV : W ≤ V)
    (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (mr : Measure G₁) [IsFiniteMeasureOnCompacts mr] {χ : Z →* ℂˣ} (f : TestFunction s χ)
    (B : V →L[ℂ] V) (hBW : ∀ x, (B x).val ∈ W)
    (hBId : ∀ x : V, x.val ∈ W → B x = x)
    (hTrace : letI : CompleteSpace V := hVc.completeSpace_coe
      IsTraceClass (D.harrisSummandRealOperator hVc hVi mr f * B))
    (P : RealRepresentation.{0, 0, 0, 0} D C) (i : P.Space ≃ₗᵢ[ℂ] W)
    (hi : ∀ (g : G₁) (x : P.Space), (i (P.action g.val x)).val =
      D.harrisNormOneRightAction hG g (i x).val) :
    letI : CompleteSpace V := hVc.completeSpace_coe
    IsTraceClass (P.integratedTestFunction mr f) ∧
      operatorTrace (D.harrisSummandRealOperator hVc hVi mr f * B) =
        operatorTrace (P.integratedTestFunction mr f) := by
  let : CompleteSpace V := hVc.completeSpace_coe
  let A₀ := D.harrisSummandRealOperator hVc hVi mr f
  let j : P.Space →ₗᵢ[ℂ] V :=
    ⟨(Submodule.inclusion hWV).comp i.toLinearEquiv.toLinearMap, i.norm_map⟩
  have hJ (x : V) : B x ∈ LinearMap.range j.toLinearMap := by
    obtain ⟨y, hy⟩ := i.surjective ⟨(B x).val, hBW x⟩
    refine ⟨y, Subtype.ext ?_⟩
    change (i y).val = (B x).val
    exact congrArg (fun z : W => z.val) hy
  let B₀ := P.integratedTestFunction mr f
  have hAj (x : P.Space) : A₀ (j x) = j (B₀ x) := by
    change D.harrisSummandRealOperator hVc hVi mr f (j x) =
      j.toContinuousLinearMap (P.integratedTestFunction mr f x)
    rw [harrisSummandRealOperator_apply, RealRepresentation.integratedTestFunction_apply,
      ← j.toContinuousLinearMap.integral_comp_comm (integrable_testFunction_action D C P mr f x)]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro g
    change f.toFun g.val • D.harrisSummandNormOneAction hVi g (j x) =
      j (f.toFun g.val • P.action g.val x)
    rw [map_smul]
    apply congrArg (fun v : V => f.toFun g.val • v)
    apply Subtype.ext
    exact (hi g x).symm
  have hRange (x : V) : (A₀ * B) x ∈ LinearMap.range j.toLinearMap := by
    obtain ⟨y, hy⟩ := hJ x
    refine ⟨B₀ y, ?_⟩
    change j (B₀ y) = A₀ (B x)
    exact (hAj y).symm.trans (congrArg A₀ hy)
  have hAB (x : P.Space) : (A₀ * B) (j x) = j (B₀ x) := by
    change A₀ (B (j x)) = j (B₀ x)
    rw [hBId (j x) (show (j x).val ∈ W from (i x).prop)]
    exact hAj x
  exact operatorTrace_eq_of_isometric_range j (A₀ * B) B₀ hTrace hRange hAB

set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The trace of the product on a nonzero-level automorphic summand factors
as the real trace on its column times the algebraic trace on the finite level
space. Trace-class membership of the real integral follows from the product
trace class at the rank-one projector. -/
theorem AutomorphicTensorFactors.summandTrace_factorization
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (mf : Measure Gf) [mf.IsHaarMeasure] [mf.IsMulRightInvariant]
    (hmf : mf (K.subgroup : Set Gf) = 1)
    (hK₀ : IsCompact (K₀ : Set Ga)) (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (mr : Measure G₁) [IsFiniteMeasureOnCompacts mr] (f : TestFunction s χ)
    (hTrace : letI : CompleteSpace V := hVc.completeSpace_coe
      ∀ a : LevelHeckeAlgebra ℂ K.subgroup, IsTraceClass
        (D.harrisSummandRealOperator hVc hVi mr f * D.harrisSummandLevelOperator K χ mf a hVc hVi))
    (q : U[χ, K]) (hq : q ≠ 0) (hWV : T.hilbertColumn D C q.val ≤ V)
    (P : RealRepresentation.{0, 0, 0, 0} D C) (i : P.Space ≃ₗᵢ[ℂ] T.hilbertColumn D C q.val)
    (hi : ∀ (g : G₁) (x : P.Space), (i (P.action g.val x)).val =
      D.harrisNormOneRightAction hG g (i x).val) :
    letI : CompleteSpace V := hVc.completeSpace_coe
    ∃ tr : ℂ, P.HasTrace mr f.toFun tr ∧
      ∀ a : LevelHeckeAlgebra ℂ K.subgroup,
        operatorTrace (D.harrisSummandRealOperator hVc hVi mr f *
          D.harrisSummandLevelOperator K χ mf a hVc hVi) =
          LinearMap.trace ℂ (U[χ, K]) (p[χ, K] a) * tr := by
  let W := T.hilbertColumn D C q.val
  let U₀ := U[χ, K]
  let M := LevelHeckeAlgebra ℂ K.subgroup
  let A₀ := D.harrisSummandRealOperator hVc hVi mr f
  let p := p[χ, K]
  let : CompleteSpace V := hVc.completeSpace_coe
  let B (a : M) := D.harrisSummandLevelOperator K χ mf a hVc hVi
  have hU : U₀ ≠ ⊥ := by
    intro he
    have hq₀ : q.val ∈ (⊥ : Submodule ℂ T.finite) := he ▸ q.prop
    exact hq (Subtype.ext (by simpa using hq₀))
  obtain ⟨L, hLa, hL⟩ := T.exists_levelEndomorphismLift D C K χ mf hmf hK₀ hVc hVi hU
  let : Module.Finite ℂ U₀ := (T.finiteScaleTwist_isAdmissible D C χ).2 K.openSubgroup
  let : IsSimpleModule (LevelHeckeAlgebra ℂ K.subgroup) U₀ :=
    (fixedIrreducibleLevelHecke.{0, 0} (k := ℂ) K).1 π[χ]
      (T.finiteScaleTwist_isAdmissible D C χ).1
      ((isIrreducible_twist_iff (finiteScaleTwistCharacter s χ)⁻¹ T.finiteAction).mpr
        T.finiteIrreducible) hU
  have hp : Function.Surjective p := surjective_action_of_simple_of_isAlgClosed
  have hLa' (a : M) : L (p a) = B a := hLa a
  have hLA (r : Module.End ℂ U₀) : Commute A₀ (L r) := by
    obtain ⟨a, rfl⟩ := hp r
    exact (hLa' a).symm ▸ D.harrisSummandRealOperator_commutes_levelOperator K χ mf a hVc hVi mr f
  have hTL (r : Module.End ℂ U₀) : IsTraceClass (A₀ * L r) := by
    obtain ⟨a, rfl⟩ := hp r
    exact (hLa' a).symm ▸ hTrace a
  let : Module.Projective ℂ U₀ := Module.Projective.of_basis (Module.Basis.ofVectorSpace ℂ U₀)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hq
  let e := l.smulRight q
  obtain ⟨a, ha⟩ := hp e
  obtain ⟨hImg, hId⟩ := T.levelProjector_image D C K χ mf hmf hK₀ hVc hVi q l hl a ha
  have hE : L e = B a := (congrArg L ha).symm.trans (hLa' a)
  have hEApply (x : V) : (L e x).val =
      D.harrisFiniteIntegratedAction hG mf χ (toSchwartzBruhat K a) x.val :=
    (congrArg (fun R : V →L[ℂ] V => (R x).val) hE).trans
      (D.harrisSummandLevelOperator_coe K χ mf a hVc hVi x)
  have hW (x : V) : (L e x).val ∈ W := by
    exact (hEApply x).symm ▸ hImg x.val x.prop
  have hIe (x : V) (hx : x.val ∈ W) : L e x = x :=
    Subtype.ext ((hEApply x).trans (hId x.val hx))
  let B₀ := P.integratedTestFunction mr f
  obtain ⟨hB, ht⟩ := summandRankOneTrace D C hWV hVc hVi mr f (L e) hW hIe (hTL e) P i hi
  refine ⟨operatorTrace B₀, (hasTrace_iff_integratedTestFunction D C P mr f _).mpr ⟨hB, rfl⟩, ?_⟩
  intro b
  change operatorTrace (A₀ * B b) =
    LinearMap.trace ℂ U₀ (p b) * operatorTrace B₀
  calc
    _ = operatorTrace (A₀ * L (p b)) :=
      congrArg (fun B' => operatorTrace (A₀ * B')) (hLa' b).symm
    _ = LinearMap.trace ℂ U₀ (p b) * operatorTrace (A₀ * L e) :=
      operatorTrace_mul_endomorphismLift L A₀ hL hLA hTL q l hl (p b)
    _ = _ := congrArg (fun z : ℂ => LinearMap.trace ℂ U₀ (p b) * z) ht

end Langlands.Shimura.CentralSimpleUnitaryData
