import Langlands.Representation.RealReductive.VoganNoncompactTrace
import Langlands.Representation.RealReductive.VoganSplitChamber
import Langlands.Representation.RealReductive.VoganDerivedWeight
import Langlands.Representation.RealReductive.VoganCompactTransferFrame
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CompactCartanRootCharacterDifferential

/-! # Compact determinant correction of a Vogan character -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive.VoganCharacterData

open RealReductiveGroup
universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R)

local notation "W" => Module.Dual ℂ γ.cartan.complexLie
local notation "U" => γ.thetaParabolic.ambientNilradical
local notation "V" => γ.thetaParabolic.noncompactNilradical
local notation "B" => R.complexLieAlgebra
local notation "T" => γ.cartan.compactSubgroup

theorem compact_stable (t : T) (Y : B) (hY : Y ∈ V) : R.complexAdjoint (t : G) Y ∈ V := by
  obtain ⟨t,ht⟩ := t
  have htc : t ∈ R.maximalCompact := ht.2
  change R.complexAdjoint t Y ∈ V
  rw [← γ.splitPair_zeroLevi γ.splitChamber.pair γ.splitChamber.restriction.choose] at ht
  obtain ⟨x,_,hx⟩ := ht
  have hk : x ∈ γ.thetaParabolic.levi.group.maximalCompact :=
    (γ.thetaParabolic.levi.mem_maximalCompact x).mpr (by rw [← hx] at htc; exact htc)
  have he := γ.thetaParabolic.pairAdjoint_mem_noncompactNilradical ⟨x,hk⟩ Y hY
  rw [pairAdjoint_eq_complexAdjoint] at he
  rw [← hx]
  exact he

/-- Adjoint action of the compact Cartan on the noncompact part of the nilradical. -/
def compactAction : (T) →* Module.End ℂ (V) where
  toFun t := (R.complexAdjoint (t : G)).toLinearMap.restrict (γ.compact_stable t)
  map_one' := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    change R.complexAdjoint 1 Y = Y.val
    rw [map_one]
    rfl
  map_mul' t s := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    change R.complexAdjoint (t.val * s.val) Y = R.complexAdjoint t.val (R.complexAdjoint s.val Y)
    rw [map_mul]
    rfl

/-- The determinant character on `𝔲 ∩ 𝔭`. -/
def compactDeterminant : (T) →* ℂˣ := (LinearMap.det.comp γ.compactAction).toHomUnits

theorem continuous_compactDeterminant : Continuous γ.compactDeterminant := by
  apply Units.isEmbedding_val₀.continuous_iff.2
  let b := Module.finBasis ℂ (V)
  change Continuous fun t => LinearMap.det (γ.compactAction t)
  simp_rw [← LinearMap.det_toMatrix b]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  obtain ⟨φ,hφ⟩ := LinearMap.exists_extend (b.coord i)
  have he : (fun t : T => LinearMap.toMatrix b b (γ.compactAction t) i j) =
      fun t : T => φ (R.complexAdjoint t.val (b j : B)) := by
    funext t
    rw [LinearMap.toMatrix_apply]
    exact (LinearMap.congr_fun hφ (γ.compactAction t (b j))).symm
  rw [he]
  exact (R.continuous_apply_complexAdjoint φ _).comp continuous_subtype_val

private theorem compact_basis (X : γ.cartan.compactLie) :
    ∃ (ι : Type u) (_ : Finite ι) (b : Module.Basis ι ℂ (V)) (c : ι → ℂ),
      ∀ i, ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), (b i : B)⁆ = c i • (b i : B) := by
  classical
  obtain ⟨a,ha⟩ := γ.exists_nilBasis
  let p := γ.noncompactProjection
  obtain ⟨ι,j,hj,hs,hi⟩ := exists_linearIndependent' ℂ (p ∘ a)
  have hspan : Submodule.span ℂ (Set.range ((p ∘ a) ∘ j)) = ⊤ := by
    rw [hs, Set.range_comp, ← Submodule.map_span, a.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr fun Y => ⟨_,γ.noncompactProjection_inclusion Y⟩
  let b := Module.Basis.mk hi hspan.ge
  let H := γ.cartan.ofReal ⟨X,X.2.1⟩
  refine ⟨ι, Finite.of_injective j hj, b, fun i => (j i).val H, fun i => ?_⟩
  have he : b i = p (a (j i)) := Module.Basis.mk_apply _ _ _
  rw [he]
  let Y := (a (j i) : B)
  change ⁅(H : B), (2 : ℂ)⁻¹ • (Y - R.complexLieCartan Y)⁆ =
    (j i).val H • ((2 : ℂ)⁻¹ • (Y - R.complexLieCartan Y))
  rw [lie_smul (R := ℂ) (2 : ℂ)⁻¹ (H : B), lie_sub, ha (j i) H,
    VoganCartan.theta_mem_rootSpace (ha (j i)) H, γ.cartan.thetaWeight_compact (j i) X,
    ← smul_sub, smul_comm]

private theorem diagonal_matrix {E : Type*} [AddCommGroup E] [Module ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ E) (f : Module.End ℂ E)
    (c : ι → ℂ) (h : ∀ i, f (b i) = c i • b i) :
    LinearMap.toMatrix b b f = Matrix.diagonal c := by
  ext i j
  rw [LinearMap.toMatrix_apply,h,map_smul,b.repr_self,Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The exponential of the compact trace computes the correction character. -/
theorem compactDeterminant_exp (X : γ.cartan.compactLie) :
    (γ.compactDeterminant (γ.cartan.compactExp X) : ℂ) =
      Complex.exp ((γ.cartan.rhoParabolic γ.weight + γ.cartan.rhoImaginary γ.weight -
        (2 : ℂ) • γ.cartan.rhoCompactImaginary γ.weight) (γ.cartan.ofReal ⟨X,X.2.1⟩)) := by
  classical
  obtain ⟨ι,hι,b,c,hc⟩ := γ.compact_basis X
  let := Fintype.ofFinite ι
  let f : Module.End ℂ (V) := b.constr ℂ fun i => c i • b i
  have hf (i : ι) : f (b i) = c i • b i := b.constr_basis ℂ _ _
  let H := γ.cartan.ofReal ⟨X,X.2.1⟩
  have hlie : (V).subtype.comp f =
      (LieAlgebra.ad ℂ (B) H.val).comp (V).subtype := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,hf]
    exact (hc i).symm
  have ht := γ.trace_noncompact H f (LinearMap.congr_fun hlie)
  let g := γ.compactAction (γ.cartan.compactExp X)
  have hg (i : ι) : g (b i) = Complex.exp (c i) • b i :=
    Subtype.ext (R.complexAdjoint_exp_apply_of_lie_eq_smul (hc i))
  change LinearMap.det g = Complex.exp (γ.cartan.rhoParabolic γ.weight H +
    γ.cartan.rhoImaginary γ.weight H - 2 * γ.cartan.rhoCompactImaginary γ.weight H)
  rw [← ht, LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.det_toMatrix b,
    diagonal_matrix b f c hf, diagonal_matrix b g (fun i => Complex.exp (c i)) hg,
    Matrix.det_diagonal, Matrix.trace_diagonal, Complex.exp_sum]

/-- Divide the original compact character by the noncompact determinant. -/
def inducingCompactCharacter : (T) →* ℂˣ := γ.compactCharacter / γ.compactDeterminant

theorem continuous_inducingCompactCharacter : Continuous γ.inducingCompactCharacter :=
  (γ.continuousCharacter.comp (continuous_subtype_val.subtype_mk _)).mul
    γ.continuous_compactDeterminant.inv

theorem hasCompactCharacter : γ.thetaParabolic.HasCompactCharacter γ.cartan γ.weight
    γ.compactCharacter γ.inducingCompactCharacter := by
  refine ⟨γ.compact_stable,fun t => ?_,fun X s => ?_⟩
  · change (γ.compactCharacter t : ℂ) = ((γ.compactCharacter t / γ.compactDeterminant t : ℂˣ) : ℂ) *
      (γ.compactDeterminant t : ℂ)
    rw [← Units.val_mul, div_mul_cancel]
  · let t := γ.cartan.compactExp (s • X)
    have h : (γ.compactCharacter t : ℂ) = _ := γ.differential ⟨X,X.2.1⟩ s
    have he : γ.cartan.ofReal ⟨(s • X : γ.cartan.compactLie).val,(s • X).2.1⟩ = (s : ℂ) • γ.cartan.ofReal ⟨X,X.2.1⟩ := by
      apply Subtype.ext
      change (1 : ℂ) ⊗ₜ[ℝ] (s • (X : R.lieAlgebra)) = (s : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
      rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change ((γ.compactCharacter t / γ.compactDeterminant t : ℂˣ) : ℂ) = _
    rw [Units.val_div_eq_div_val,h,γ.compactDeterminant_exp,he,map_smul,← Complex.exp_sub]
    congr 1
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    ring

local notation "P" => γ.splitChamber.pair

/-- The zero Levi mapped into the compact Cartan by the ambient inclusion. -/
def zeroLeviToCompact : (P).zeroLeviSubgroup →* (T) where
  toFun m := ⟨m.1, by
    have hm : (m.1 : G) ∈ (P).zeroLeviSubgroup.map
        (R.complexLieNormalizer γ.thetaParabolic.lie).subtype := ⟨_, m.2, rfl⟩
    rw [γ.splitPair_zeroLevi (P) γ.splitChamber.restriction.choose] at hm
    exact hm⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inducing character of the minimal pair in the θ-stable Levi. -/
def inducingCharacter : (P).zeroLeviSubgroup →* ℂˣ :=
  γ.inducingCompactCharacter.comp γ.zeroLeviToCompact

/-- The θ-stable parabolic, minimal pair, zero-Levi character and exponent meet all the
root, chamber and differential conditions of the standard module construction. -/
theorem hasThetaStableData : γ.HasThetaStableData γ.thetaParabolic (P)
    γ.inducingCharacter γ.splitChamber.exponent := by
  have hp := γ.splitChamber.restriction.choose
  refine ⟨γ.thetaParabolic_hasRootGeometry,γ.cartan_mem_levi γ.thetaParabolic_hasRootGeometry,
    ?_,γ.zeroLevi_abelian (P) hp,γ.splitPair_zeroLevi (P) hp,?_,γ.splitChamber.restriction,
    γ.splitChamber.nonpositive,γ.shiftedWeight_derived,γ.inducingCompactCharacter,?_,
    γ.hasCompactCharacter⟩
  · rw [hp]
    exact γ.split_maximal
  · exact γ.continuous_inducingCompactCharacter.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  · exact fun m t he => congrArg γ.inducingCompactCharacter (Subtype.ext he : γ.zeroLeviToCompact m = t)

end Langlands.RealReductive.VoganCharacterData
