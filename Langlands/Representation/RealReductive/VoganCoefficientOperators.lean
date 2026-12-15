import Langlands.Representation.RealReductive.VoganCompactDifferential

/-! # Common differential operators on fine coefficients -/

noncomputable section
open scoped Real TensorProduct
namespace Langlands.RealReductive
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCompactType
variable (μ : VoganCompactType.{u,v,w} R) (l : Module.Dual ℂ μ.module.Space)

/-- The coefficient with the vector on the right. -/
def rightCoefficient : μ.module.Space →ₗ[ℂ] C(R.maximalCompact,ℂ) where
  toFun x := ⟨_, μ.module.isGKModule.2.1 x l⟩
  map_add' x y := by ext k; exact (l.comp (μ.module.groupAction k)).map_add x y
  map_smul' a x := by ext k; exact (l.comp (μ.module.groupAction k)).map_smul a x

theorem rightCoefficient_apply (x : μ.module.Space) (k : R.maximalCompact) :
    μ.rightCoefficient l x k = l (μ.module.groupAction k x) := rfl

/-- Linear dependence of the compact differential on the real generator. -/
def differentialLinear : R.realKAlgebra →ₗ[ℝ] Module.End ℂ μ.module.Space where
  toFun := μ.compactDifferential
  map_add' X Y := by
    unfold compactDifferential
    rw [← map_add]
    congr 1
    exact Subtype.ext (TensorProduct.tmul_add _ (X : R.lieAlgebra) (Y : R.lieAlgebra))
  map_smul' a X := by
    change μ.module.lieAction _ = a • μ.module.lieAction _
    rw [← Complex.coe_smul,← map_smul]
    congr 1
    apply Subtype.ext
    change (1 : ℂ) ⊗ₜ[ℝ] (a • (X : R.lieAlgebra)) = (a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
    rw [Complex.coe_smul,TensorProduct.tmul_smul]
    rfl

attribute [local instance 100] LieRing.ofAssociativeRing

theorem differential_bracket (Y Z : R.realKAlgebra) :
    μ.compactDifferential ⁅Y,Z⁆ = μ.compactDifferential Y * μ.compactDifferential Z -
      μ.compactDifferential Z * μ.compactDifferential Y := by
  have he : R.compactTmul 1 ⁅Y,Z⁆ = ⁅R.compactTmul 1 Y,R.compactTmul 1 Z⁆ := by
    apply Subtype.ext
    change (1 : ℂ) ⊗ₜ[ℝ] ⁅(Y : R.lieAlgebra),(Z : R.lieAlgebra)⁆ =
      ⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra),(1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul,one_mul]
  unfold compactDifferential
  rw [he,LieHom.map_lie]
  rfl

/-- Half-difference of right translations by positive and negative quarter turns. -/
def quarterDifference (X : R.realKAlgebra) : C(R.maximalCompact,ℂ) →L[ℂ] C(R.maximalCompact,ℂ) :=
  let T (s : ℝ) := ContinuousMap.compCLM ℂ ℂ
    (⟨fun k => k * R.maximalCompactOneParameter X.property s,continuous_id.mul continuous_const⟩ :
      C(R.maximalCompact,R.maximalCompact))
  (2 : ℂ)⁻¹ • (T (π / 2) - T (-π / 2))

theorem coefficient_scalar (X : R.realKAlgebra) (c : ℝ → ℂ) (x : μ.module.Space) (hx : x ≠ 0)
    (h : ∀ s, μ.module.groupAction (R.maximalCompactOneParameter X.property s) x = c s • x) :
    μ.compactDifferential X x = deriv c 0 • x := by
  have h0 := (R.isPairTangent_maximalCompactOneParameter X.property).1
  have hd (q : Module.Dual ℂ μ.module.Space) := μ.hasDerivAt_compactCoefficient X x q 0
  simp only [h0,map_one,Module.End.one_apply,h,map_smul,smul_eq_mul] at hd
  obtain ⟨q,hq⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  have hc : HasDerivAt c (q (μ.compactDifferential X x)) 0 := by simpa [hq] using hd q
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro p
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,hc.deriv]
  exact (hd p).unique (hc.mul_const (p x))

end VoganCompactType

namespace ParabolicPair
variable (P : ParabolicPair R)

/-- A zero-weight compact direction exponentiates in the compact Levi. -/
def zeroWeightPath (hp : P.IsMinimal) (X : R.realKAlgebra)
    (hx : ((X : R.lieAlgebra) : A) ∈ P.rootSpace 0) (t : ℝ) : P.zeroLeviSubgroup :=
  ⟨R.maximalCompactOneParameter X.property t, by
    rw [P.zeroLeviSubgroup_eq_leviSubgroup_inf_maximalCompact hp]
    refine ⟨?_,(R.maximalCompactOneParameter X.property t).property⟩
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    have := moduleNormedRing_completeSpace A
    change R.exp (t • (X : R.lieAlgebra)) ∈ P.leviSubgroup
    rw [← P.toUnits_mem_leviUnits_iff,R.toUnits_exp]
    apply P.expUnit_mem_leviUnits (t • (X : R.lieAlgebra)).property
    intro H hH
    have h := (P.mem_rootSpace.mp hx).2 ⟨H,hH⟩
    rw [LinearMap.zero_apply,zero_smul,sub_eq_zero] at h
    exact (show Commute ((X : R.lieAlgebra) : A) H from h.symm).smul_left t⟩

end ParabolicPair

namespace VoganCharacterData
open VoganCompactType
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group}
local notation "L" => Q.levi.group
local notation "K" => Q.levi.group.maximalCompact
local notation "E" => C(K,ℂ)
local notation "B" => (C(K,ℂ) →L[ℂ] C(K,ℂ))

theorem IsFineCompactType.reduced_coefficient (h : γ.IsFineCompactType Q P δ ν μ)
    (Y : (L).realKAlgebra) (hy : Y ∈ P.reducedGenerators)
    (l : Module.Dual ℂ μ.module.Space) (x : μ.module.Space) :
    μ.rightCoefficient l (μ.compactDifferential Y x) = quarterDifference Y (μ.rightCoefficient l x) := by
  obtain ⟨α,ha,T,rfl⟩ := hy
  rw [h.generator_quarter_turn ha T]
  ext k
  let g := (L).maximalCompactOneParameter T.compactGenerator.property
  change l (μ.module.groupAction k _) = (2 : ℂ)⁻¹ •
    (l (μ.module.groupAction (k * g (π / 2)) x) - l (μ.module.groupAction (k * g (-π / 2)) x))
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,map_mul,Module.End.mul_apply,map_smul,map_sub,g]

variable (h : γ.HasThetaStableData Q P δ ν)
include h in
private theorem generator_operator (Y : (L).realKAlgebra) (hy : Y ∈ P.compactGenerators) :
    ∃ T : B, ∀ μ : VoganCompactType.{u,v,w} (L), γ.IsFineCompactType Q P δ ν μ →
      ∀ x : μ.module.Space, x ≠ 0 →
      (∀ m : P.zeroLeviSubgroup, ∃ hm : m.1 ∈ K, μ.module.groupAction ⟨m,hm⟩ x = (δ m : ℂ) • x) →
      ∀ l : Module.Dual ℂ μ.module.Space,
      μ.rightCoefficient l (μ.compactDifferential Y x) = T (μ.rightCoefficient l x) := by
  rcases hy with hz|hr|⟨U,hu,V,hv,rfl⟩
  · let c (t : ℝ) : ℂ := δ (P.zeroWeightPath h.isMinimal Y hz t)
    refine ⟨deriv c 0 • ContinuousLinearMap.id ℂ (E), fun μ _ x hx hm l => ?_⟩
    have he (s : ℝ) : μ.module.groupAction ((L).maximalCompactOneParameter Y.property s) x = c s • x :=
      (hm (P.zeroWeightPath h.isMinimal Y hz s)).choose_spec
    rw [μ.coefficient_scalar Y c x hx he,map_smul]
    rfl
  · exact ⟨quarterDifference Y,fun μ hf x _ _ l => hf.reduced_coefficient Y hr l x⟩
  · refine ⟨(quarterDifference U).comp (quarterDifference V) -
        (quarterDifference V).comp (quarterDifference U), fun μ hf x _ _ l => ?_⟩
    rw [μ.differential_bracket,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,map_sub,
      hf.reduced_coefficient U hu,hf.reduced_coefficient V hv,hf.reduced_coefficient V hv,
      hf.reduced_coefficient U hu]
    rfl

include h in
/-- A single linear family of bounded operators differentiates the coefficients of all
fine types on vectors transforming by the inducing character. -/
theorem HasThetaStableData.coefficient_operators :
    ∃ T : (L).realKAlgebra →ₗ[ℝ] B, ∀ μ : VoganCompactType.{u,v,w} (L),
      γ.IsFineCompactType Q P δ ν μ → ∀ x : μ.module.Space, x ≠ 0 →
      (∀ m : P.zeroLeviSubgroup, ∃ hm : m.1 ∈ K, μ.module.groupAction ⟨m,hm⟩ x = (δ m : ℂ) • x) →
      ∀ (l : Module.Dual ℂ μ.module.Space) (Y : (L).realKAlgebra),
      μ.rightCoefficient l (μ.compactDifferential Y x) = T Y (μ.rightCoefficient l x) := by
  let hs := (P.span_compactGenerators h.isMinimal).ge
  let b := Module.Basis.ofSpan hs
  choose T ht using fun i => generator_operator.{u,v,w} h (b i)
    (Module.Basis.ofSpan_subset hs (Set.mem_range_self i))
  refine ⟨b.constr ℝ T,fun μ hf x hx hm l => ?_⟩
  let f : (L).realKAlgebra →ₗ[ℝ] (E) := (μ.rightCoefficient l).restrictScalars ℝ ∘ₗ
    ((LinearMap.applyₗ (R := ℂ) x).restrictScalars ℝ ∘ₗ μ.differentialLinear)
  let q : (L).realKAlgebra →ₗ[ℝ] (E) :=
    ((ContinuousLinearMap.apply ℂ (E) (μ.rightCoefficient l x)).toLinearMap.restrictScalars ℝ) ∘ₗ
      b.constr ℝ T
  have he : f = q := by
    apply b.ext
    intro i
    change μ.rightCoefficient l (μ.compactDifferential (b i) x) =
      (b.constr ℝ T) (b i) (μ.rightCoefficient l x)
    rw [b.constr_basis]
    exact ht i μ hf x hx hm l
  exact fun Y => DFunLike.congr_fun he Y

end VoganCharacterData
end Langlands.RealReductive
