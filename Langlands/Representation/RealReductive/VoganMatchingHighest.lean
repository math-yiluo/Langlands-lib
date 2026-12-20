import Langlands.Representation.RealReductive.VoganTransferHighest
import Langlands.Representation.RealReductive.CompactHighestTest

/-! # Matching highest vectors on the compact Levi and the connected compact model -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup Langlands.Archimedean HarishChandraPair Langlands.Algebra
open scoped TensorProduct
open private RealReductiveGroup.exists_isSl2Triple_ellipticCartan from
  Langlands.Representation.RealReductive.EllipticCartanRootAlgebra
open private RealReductiveGroup.rootPairing_self_pos from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w

private theorem pull_triple {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    (j : L →ₗ⁅ℂ⁆ M) (hj : Function.Injective j) {H E F : L}
    (t : IsSl2Triple (j H) (j E) (j F)) : IsSl2Triple H E F := by
  refine ⟨fun h => t.h_ne_zero (by rw [h,map_zero]),hj ?_,hj ?_,hj ?_⟩
  · rw [LieHom.map_lie,t.lie_e_f]
  · rw [LieHom.map_lie,t.lie_h_e_nsmul,map_nsmul]
  · rw [LieHom.map_lie,t.lie_h_f_nsmul,map_neg,map_nsmul]

private theorem triple_nonneg {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    {H E F : L} (t : IsSl2Triple H E F) (x : V) (hx : x ≠ 0) {c : ℂ}
    (he : d H x = c • x) (hk : d E x = 0) : 0 ≤ c.re := by
  let : LieRingModule L V := LieRingModule.compLieHom _ d
  let : LieModule ℂ L V := LieModule.compLieHom _ d
  have hp : t.HasPrimitiveVectorWith x c := ⟨hx,he,hk⟩
  obtain ⟨n,rfl⟩ := hp.exists_nat
  simp

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} {μ : VoganCompactType.{u,v,w} Q.levi.group}
local notation "C" => R.compactModel
local notation "L" => Q.levi.group
local notation "j" => Q.modelInclusion
namespace VoganCharacterData.BottomCartan
variable (B : γ.BottomCartan) (h : Q.HasRootGeometry γ.cartan γ.weight)
  {α lam : B.T →ₗ[ℝ] ℂ} {x : μ.module.Space}

include h in
theorem root_lift (hd : α B.D = 0) {E : (C).complexLieAlgebra} (he : E ∈ (C).rootSpace B.T α) :
    ∃ Y : (L).kAlgebra, (j) Y = E := by
  have hc : ⁅γ.compactGradingPoint,R.compactModelComplex E⁆ = 0 := by
    have hz : γ.compactGradingPoint = R.compactModelComplex
        ((-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] B.D.val)) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one,compactModelComplex_tmul,B.hz]
    have hs (z : ℂ) (X Y : (C).complexLieAlgebra) : ⁅z • X,Y⁆ = z • ⁅X,Y⁆ :=
      smul_lie (R := ℂ) z X Y
    rw [hz,← LieEquiv.map_lie,hs,((C).mem_rootSpace B.T).mp he B.D,hd,zero_smul,smul_zero,map_zero]
  obtain ⟨Y,hY⟩ := h.compactLift hc
  refine ⟨Y,?_⟩
  change R.compactModelComplex.symm (Q.compactLieInclusion Y) = E
  rw [hY,LieEquiv.symm_apply_apply]

set_option maxHeartbeats 800000 in
theorem levi_dominant (hx : B.IsTransferHighest h μ lam x)
    (ha : α ∈ B.positives) (hd : (α B.D).im = 0) : 0 ≤ (C).rootPairing B.T lam α := by
  have : ConnectedSpace (Subgroup.connectedComponentOfOne R.maximalCompact) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hα : (C).IsRoot B.T α := ha.1
  have hd' : α B.D = 0 := Complex.ext ((compactCartanRootNegation (C) B.T B.ht α hα).1 B.D) hd
  obtain ⟨E,hE,F,hF,t⟩ := RealReductiveGroup.exists_isSl2Triple_ellipticCartan (C)
    (C).isInnerType_of_connectedSpace B.ht.isEllipticCartan hα
  obtain ⟨e,he⟩ := B.root_lift h hd' hE
  obtain ⟨f,hf⟩ := B.root_lift h (α := -α) (by simp [hd']) hF
  let H := (C).corootVector B.T α
  let c := 2 / α H
  have ht : IsSl2Triple (c • B.liftOne h H) e f := by
    apply pull_triple (j) Q.modelInclusion_injective
    rw [map_smul,B.model_liftOne,he,hf]
    exact t
  have := μ.finite
  have hl : 0 ≤ (C).compactCartanCorootEvaluation α lam := by
    rw [compactCartanCorootEvaluation_eq_re_normalized (C) B.ht hα]
    apply triple_nonneg (Q.transferLie μ) ht x hx.1
    · rw [map_smul,LinearMap.smul_apply,hx.2.1,smul_smul]
    · exact hx.2.2 α ha e (by rw [he]; exact hE)
  rw [compactCartanCorootEvaluation_apply] at hl
  exact nonneg_of_mul_nonneg_right hl (div_pos (by norm_num)
    (RealReductiveGroup.rootPairing_self_pos (C) B.ht hα))

theorem dominant (hm : γ.IsFineCompactLabel Q P δ ν μ) (hx : B.IsTransferHighest h μ lam x) :
    (C).IsCompactCartanDominantIntegralWeight B.T B.positives lam := by
  refine hm.transfer_dominant B.ht B.hd B.chamber B.hz
    (B.transfer_of_eigen h (μ := μ) lam x hx.1 hx.2.1)
    (B.integral_of_eigen h (μ := μ) lam x hx.1 hx.2.1) ?_
  exact fun β hb => B.levi_dominant h hx hb.1.1

/-- A highest vector of the twisted Levi type paired with a highest vector of the same
weight in a compact model representation with irreducible differential. -/
structure MatchingHighest (μ : VoganCompactType.{u,v,w} Q.levi.group) where
  weight : B.T →ₗ[ℝ] ℂ
  x : μ.module.Space
  highest : B.IsTransferHighest h μ weight x
  test : ModuleRep.{v,u,u} (C).compactPair
  finite : FiniteDimensional ℂ test.Space
  irred : IsIrreducibleLieRepresentation test.lieAction
  y : test.Space
  ne : y ≠ 0
  mem : y ∈ (C).compactCartanKHighestWeightSpace B.ht B.positives test.lieAction weight

theorem exists_matchingHighest (hm : γ.IsFineCompactLabel Q P δ ν μ) :
    Nonempty (B.MatchingHighest h μ) := by
  have : ConnectedSpace (Subgroup.connectedComponentOfOne R.maximalCompact) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨lam,x,hx⟩ := B.exists_transferHighest h μ
  obtain ⟨E,hf,hi,y,hy,he⟩ := (C).exists_compactHighestTest B.ht B.hd (B.dominant h hm hx)
  exact ⟨lam,x,hx,E,hf,hi,y,hy,he⟩

end VoganCharacterData.BottomCartan
end Langlands.RealReductive
