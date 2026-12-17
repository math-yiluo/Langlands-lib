import Langlands.Representation.RealReductive.VoganWallSpectrum
import Langlands.Representation.RealReductive.VoganCartanRootDecomposition
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem

/-! # Real root lifts from compact fixed vectors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup LieAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "L" => R.lieAlgebra

namespace VoganCartan
variable (C : VoganCartan R)

/-- The real Cartan coefficient obtained by pairing the bracket with a linear form. -/
def bracketCoefficient (y : R.lieAlgebra) (l : Module.Dual ℝ R.lieAlgebra) : C.lie →ₗ[ℝ] ℂ :=
  Complex.ofRealCLM.toLinearMap ∘ₗ l ∘ₗ (-LieModule.toEnd ℝ R.lieAlgebra R.lieAlgebra y) ∘ₗ
    C.lie.toSubmodule.subtype

theorem exists_weight_of_line (y : R.lieAlgebra) (hy : y ≠ 0)
    (hs : ∀ H : C.lie, ∃ c : ℝ, ⁅H.val,y⁆ = c • y) :
    ∃ β : Module.Dual ℂ C.complexLie, (1 : ℂ) ⊗ₜ[ℝ] y ∈ C.rootSpace β ∧
      ∀ (H : C.lie) (c : ℝ), ⁅H.val,y⁆ = c • y → β (C.ofReal H) = (c : ℂ) := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (V := ↥R.lieAlgebra) ℝ hy
  obtain ⟨β,hβ⟩ := C.restrictWeight_bijective.surjective (C.bracketCoefficient y f)
  have ev (H : C.lie) (c : ℝ) (he : ⁅H.val,y⁆ = c • y) : C.restrictWeight β H = (c : ℂ) := by
    rw [hβ]
    change (f (-⁅y,H.val⁆) : ℂ) = _
    rw [lie_skew]
    rw [he,map_smul,hf,smul_eq_mul,mul_one]
  refine ⟨β,?_,ev⟩
  rw [C.rootSpace_eq,R.mem_cartanRootSpace]
  intro H
  obtain ⟨c,hc⟩ := hs H
  rw [ExtendScalars.bracket_tmul,one_mul,hc,ev H c hc,Complex.coe_smul,TensorProduct.tmul_smul]
  rfl

end VoganCartan

namespace VoganCharacterData.HasThetaStableData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  (h : γ.HasThetaStableData Q P δ ν) {α : Module.Dual ℝ P.splitPart}
local notation "C" => γ.cartan
local notation "M" => Q.levi.group

include h in
private theorem compact_zero {X : (C).lie} (hk : X.val ∈ R.realKAlgebra) :
    ∃ k ∈ P.compactZeroSpace, Q.levi.lieInclusion k.val = X.val := by
  have ha : P.splitPart = (C).ambientSplitLie := h.2.2.2.2.2.2.1.choose
  let Y : (M).lieAlgebra := ⟨X.val,h.2.1 X.val X.property⟩
  have he : Y ∈ (M).realKAlgebra := by
    rw [(M).mem_realKAlgebra,Q.levi.dagger_eq]
    exact R.mem_realKAlgebra.mp hk
  refine ⟨⟨Y,he⟩,P.mem_rootSpace.mpr ⟨Y.property,?_⟩,rfl⟩
  intro H
  have hh : (H : A) ∈ (C).ambientSplitLie := ha.le H.property
  obtain ⟨S,hS,hs⟩ := hh
  change (S : A) = (H : A) at hs
  change (H : A) * (X.val : A) - (X.val : A) * H = _
  rw [← hs,LinearMap.zero_apply,zero_smul,sub_eq_zero]
  exact ((C).commute S hS.1 X.val X.property).eq

include h in
theorem realRootLift_of_fixed (ha : α ≠ 0) (hf : P.HasCompactFixedVector α) :
    Q.HasRealRootLift C P α := by
  have hs : P.splitPart = (C).ambientSplitLie := h.2.2.2.2.2.2.1.choose
  obtain ⟨y,hy,hn,hf⟩ := hf
  let z := Q.levi.lieInclusion y
  have hz : z ≠ 0 := fun e => hn (Subtype.ext (congrArg (fun w : L => (w : A)) e))
  have compact (K : (C).lie) (hk : K.val ∈ R.realKAlgebra) : ⁅K.val,z⁆ = 0 := by
    obtain ⟨k,hk',ek⟩ := h.compact_zero hk
    unfold z
    rw [← ek,← LieHom.map_lie,hf k hk',map_zero]
  have split (S : (C).lie) (H : P.splitPart) (e : (S.val : A) = (H : A)) : ⁅S.val,z⁆ = α H • z := by
    apply Subtype.ext
    change (S.val : A) * (y : A) - (y : A) * S.val = α H • (y : A)
    rw [e]; exact (P.mem_rootSpace.mp hy).2 H
  have line (X : (C).lie) : ∃ c : ℝ, ⁅X.val,z⁆ = c • z := by
    obtain ⟨K,S,hK,hS,rfl⟩ := exists_cartan_compact_add_split (C).thetaStable X
    let H : P.splitPart := ⟨S.val,by rw [hs]; exact Submodule.mem_map_of_mem ⟨S.property,hS⟩⟩
    refine ⟨α H,?_⟩
    change ⁅K.val + S.val,z⁆ = _
    rw [add_lie,compact K hK,zero_add,split S H rfl]
  obtain ⟨β,hβ,ev⟩ := (C).exists_weight_of_line z hz line
  have spec (Y : P.splitPart) : ∃ X : (C).splitLie, ((X : L) : A) = (Y : A) ∧
      β ((C).ofReal ⟨X,X.2.1⟩) = (α Y : ℂ) := by
    have hY : (Y : A) ∈ (C).ambientSplitLie := hs.le Y.property
    obtain ⟨S,hS,e⟩ := hY
    exact ⟨⟨S,hS⟩,e,ev ⟨S,hS.1⟩ _ (split ⟨S,hS.1⟩ Y e)⟩
  have hw : (1 : ℂ) ⊗ₜ[ℝ] z ≠ 0 := by
    intro e
    apply hz
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) e
  have hr : (C).IsRoot β := by
    refine ⟨fun e => ha (LinearMap.ext fun Y => ?_),fun e => hw ?_⟩
    · obtain ⟨X,_,hX⟩ := spec Y
      rw [e,LinearMap.zero_apply] at hX
      exact Complex.ofReal_eq_zero.mp hX.symm
    · rwa [e,Submodule.mem_bot] at hβ
  refine ⟨hs,β,hr,?_,fun X => ?_,spec⟩
  · let w : (C).rootSpace β := ⟨_,hβ⟩
    have hnw : w ≠ 0 := fun e => hw (congrArg Subtype.val e)
    intro x hx
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' w hnw).mp hr.finrank_eq_one ⟨x,hx⟩
    have he : c • ((1 : ℂ) ⊗ₜ[ℝ] z) = x := congrArg Subtype.val hc
    exact ⟨c • ((1 : ℂ) ⊗ₜ[ℝ] y),by rw [map_smul]; exact he⟩
  · simpa only [Complex.ofReal_zero] using ev ⟨X,X.2.1⟩ 0 (by rw [zero_smul]; exact compact _ X.2.2)

include h in
theorem fine_of_grading {μ : VoganCompactType.{u,v,w} (M)} (hm : μ.MeetsGradingBound.{0,0}) :
    γ.IsFineCompactType Q P δ ν μ :=
  h.fine_of_fixed_lift (fun _ ha => h.realRootLift_of_fixed ha.1.1) hm

end VoganCharacterData.HasThetaStableData
end Langlands.RealReductive
