import Langlands.Representation.RealReductive.VoganNilSplitTrace

/-! # Separation of fine compact labels by the bottom spectrum -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open VoganLieResolution VoganThetaParabolic
open private VoganLieResolution.adjointEquiv from Langlands.Representation.RealReductive.VoganCompactEstimate
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} {μ : VoganCompactType.{u,v,w} Q.levi.group}
local notation "Z" => γ.compactGradingPoint
local notation "B" => R.complexTraceForm
local notation "Ad" => R.compactPair.ad
local notation "j" => Q.compactLieInclusion

/-- The compact Levi functional after twisting by the transfer determinant. -/
def VoganCharacterData.twistedScalar (γ : VoganCharacterData R) (Q : VoganThetaParabolic R) :
    Module.Dual ℂ Q.levi.group.kAlgebra :=
  (γ.leviScalar Q).comp Q.levi.group.kAlgebra.toSubmodule.subtype + Q.transferTrace

namespace VoganThetaParabolic.HasRootGeometry
variable (h : Q.HasRootGeometry γ.cartan γ.weight)
  {I J : Type} [Fintype I] [Fintype J] {b : Module.Basis I ℂ R.kAlgebra}
  {c : Module.Basis J ℂ R.complexLieAlgebra} {d f : I → ℝ} {e g : J → ℝ}
include h

theorem twistedScalar_re {Y : Q.levi.group.kAlgebra} {X : R.kAlgebra} (hy : j Y = X)
    (hd : IsRealAdBasis (Z) b d) (hf : IsRealAdBasis X b f)
    (he : IsRealAdBasis (Z).val c e) (hg : IsRealAdBasis X.val c g) :
    (γ.twistedScalar Q Y).re = (B (Z).val X.val).re +
      positiveGradeTrace e g / 2 - positiveGradeTrace d f := by
  have hy' : Q.levi.complexInclusion Y.val = X.val := congrArg Subtype.val hy
  have ht := he.trace_positive hg Q.ambientNilradical.subtype Subtype.val_injective
    (by rw [Submodule.range_subtype,h.nil_eq_positive]) (Q.nilradicalAd Y.val)
    (by intro y; rw [← hy']; rfl)
  have hu := hd.trace_positive hf Q.compactNilSpace.subtype Subtype.val_injective
    (by rw [Submodule.range_subtype,h.compactNil_eq_positive]) (Q.compactNilAd Y)
    (by intro y; rw [← hy]; rfl)
  change (B (Z).val (Q.levi.complexInclusion Y.val) - (2 : ℂ)⁻¹ *
    LinearMap.trace ℂ _ (Q.nilradicalAd Y.val) + Q.transferTrace Y).re = _
  rw [hy',inv_mul_eq_div,Complex.add_re,Complex.sub_re,Complex.div_ofNat_re,ht]
  rw [Q.nilradical_trace_split,Complex.add_re,hu] at ht
  linarith

omit h in
private theorem trace_self (d : I → ℝ) : positiveGradeTrace d d / 2 = halfPositiveSum d := by
  unfold positiveGradeTrace halfPositiveSum
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact (max_eq_left hi.le).symm
  · exact (max_eq_right (le_of_not_gt hi)).symm

theorem bottomValue_re (hd : IsRealAdBasis (Z) b d) (he : IsRealAdBasis (Z).val c e) :
    h.bottomValue.re = (B (Z).val (Z).val).re + halfPositiveSum e - 2 * halfPositiveSum d := by
  obtain ⟨Y,hy⟩ := h.compactLift (lie_self (Z))
  rw [h.bottomValue_eq Y hy]
  change (γ.twistedScalar Q Y).re = _
  rw [h.twistedScalar_re hy hd hd he he,trace_self,← trace_self d]
  ring
end VoganThetaParabolic.HasRootGeometry

namespace VoganCharacterData.IsFineCompactLabel
private theorem trace_strict (k : R.maximalCompact) (hne : Ad k (Z) ≠ Z) :
    (B (Z).val (Ad k (Z)).val).re < (B (Z).val (Z).val).re := by
  let X : R.realKAlgebra := ⟨R.maximalCompactAdjoint k γ.gradingGenerator.val,
    R.maximalCompactAdjoint_mem_realKAlgebra k γ.gradingGenerator.property⟩
  have hs : R.complexDagger (Z).val = (Z).val := imaginaryCompact_selfAdjoint γ.gradingGenerator
  have hs' : R.complexDagger (Ad k (Z)).val = (Ad k (Z)).val := imaginaryCompact_selfAdjoint X
  have hn : (Ad k (Z)).val - (Z).val ≠ 0 := sub_ne_zero.mpr fun e => hne (Subtype.ext e)
  have ha : B (Ad k (Z)).val (Ad k (Z)).val = B (Z).val (Z).val := by
    change B (R.pairAdjoint k (Z).val) (R.pairAdjoint k (Z).val) = _
    rw [pairAdjoint_eq_complexAdjoint,R.complexTraceForm_complexAdjoint]
  have ht := R.complexTraceForm_complexDagger_re_pos hn
  rw [map_sub R.complexDagger,hs',hs,map_sub (B),LinearMap.sub_apply,map_sub,map_sub,ha,
    R.complexTraceForm_comm (Ad k (Z)).val (Z).val] at ht
  simp only [Complex.sub_re] at ht
  linarith

variable (hm : γ.IsFineCompactLabel Q P δ ν μ)
include hm

/-- The transfer twist restores the ambient estimate at an aligned conjugate. -/
theorem bottom_strict (k : R.maximalCompact) (ha : Aligned (Z) (Ad k (Z)))
    (hne : Ad k (Z) ≠ Z) (Y : Q.levi.group.kAlgebra) (hy : j Y = Ad k (Z))
    (x : μ.module.Space) (hx : x ≠ 0) (a : ℂ) (ha' : μ.module.lieAction Y x = a • x) :
    (a + Q.transferTrace Y).re < hm.1.1.1.bottomValue.re := by
  let X : R.realKAlgebra := ⟨R.maximalCompactAdjoint k γ.gradingGenerator.val,
    R.maximalCompactAdjoint_mem_realKAlgebra k γ.gradingGenerator.property⟩
  have h : Q.HasRootGeometry γ.cartan γ.weight := hm.1.1.1
  obtain ⟨n,m,b,c,d,f,e,g,hd,hf,he,hg⟩ := joint_compact_bases γ.gradingGenerator X ha.commute
  change IsRealAdBasis (Z) b d at hd
  change IsRealAdBasis (Ad k (Z)) b f at hf
  change IsRealAdBasis (Z).val c e at he
  change IsRealAdBasis (Ad k (Z)).val c g at hg
  obtain ⟨b₀,hb⟩ := hd.zero_basis hf (j) Q.compactLieInclusion_injective h.compactLevi_eq_ker hy
  obtain ⟨c₀,hc⟩ := he.zero_basis hg Q.levi.complexInclusion Q.leviInclusion_injective h.levi_eq_ker
    (show Q.levi.complexInclusion Y.val = (Ad k (Z)).val from congrArg Subtype.val hy)
  have hu := hm.bottom_bound (X := X) hy hb hc hx ha'
  have ht := h.twistedScalar_re hy hd hf he hg
  change (γ.leviScalar Q Y.val + Q.transferTrace Y).re = _ at ht
  have hp := zero_positive_eq (d := d) (f := f) fun i =>
    ha.signs _ _ _ (b.ne_zero i) (hf i) (hd i)
  have hq := zero_positive_le e g
  rw [hd.half_eq_of_equiv hf (VoganLieResolution.adjointEquiv R.compactPair k) rfl] at hp
  rw [he.half_eq_of_equiv hg (R.complexAdjoint (k : G)) (pairAdjoint_eq_complexAdjoint R k (Z).val).symm] at hq
  rw [h.bottomValue_re hd he,Complex.add_re]
  rw [Complex.sub_re] at hu
  rw [Complex.add_re] at ht
  linarith only [hu,ht,hp,hq,trace_strict k hne]

theorem bottomSpectrum : BottomSpectrum γ Q μ hm.1.1.1.bottomValue :=
  ⟨hm.bottom_scalar,hm.bottom_strict⟩

omit hm in
theorem equivalent_of_compactBottom {μ μ' : VoganCompactType.{u,v,0} Q.levi.group}
    {τ : VoganCompactType.{u,v,0} R} (hm : γ.IsFineCompactLabel Q P δ ν μ)
    (hm' : γ.IsFineCompactLabel Q P δ ν μ') (hb : Q.HasCompactBottom μ τ)
    (hb' : Q.HasCompactBottom μ' τ) : μ.IsEquivalent μ' :=
  BottomSpectrum.separation hm.1.1.1 hm'.bottomSpectrum hm.bottomSpectrum hb hb'
end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
