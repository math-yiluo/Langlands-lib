import Langlands.Representation.RealReductive.VoganPrincipalAction
import Langlands.Representation.RealReductive.AdjointExponential

/-! # The inducing character on derived directions of the compact Cartan -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCharacterData.HasThetaStableData
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped TensorProduct
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} (h : γ.HasThetaStableData Q P δ ν)
local notation "j" => P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra
local notation "χ₀" => HilbertRepresentation.ofCharacter δ h.continuous_character

private theorem exp_inclusion (X : P.zeroLevi.lieAlgebra) (s : ℝ) :
    R.exp (s • Q.levi.lieInclusion (j X)) = ((P.zeroLevi.exp (s • X)).val : G) := by
  rw [← map_smul,← map_smul,← P.exp_zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra]
  apply R.toUnits_injective
  change _ = (R.toUnits.comp (R.complexLieNormalizer Q.lie).subtype) _
  rw [← Q.levi.toUnits_eq,R.toUnits_exp,Q.levi.group.toUnits_exp]
  rfl

include h

theorem zeroLevi_mem_compactLie (X : P.zeroLevi.lieAlgebra) :
    Q.levi.lieInclusion (j X) ∈ γ.cartan.compactLie := by
  let Y := Q.levi.lieInclusion (j X)
  have hm (s : ℝ) : R.exp (s • Y) ∈ γ.cartan.compactSubgroup := by
    rw [← h.2.2.2.2.1,exp_inclusion]
    exact ⟨_,(P.zeroLevi.exp (s • X)).prop,rfl⟩
  refine ⟨?_, R.mem_realKAlgebra_iff_exp_smul.mpr (fun s => (hm s).2)⟩
  change Y ∈ γ.cartan.lie
  rw [← γ.cartan.thetaStable.1.self_normalizing]
  refine (γ.cartan.lie.mem_normalizer_iff Y).mpr fun Z hZ => ?_
  have he (s : ℝ) : R.adjoint (R.exp (s • Y)) Z = Z := (hm s).1 Z hZ
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  have hd := R.hasDerivAt_adjoint_exp_smul_apply Y Z 0
  simp only [he] at hd
  rw [hd.unique (hasDerivAt_const _ _)]
  exact γ.cartan.lie.zero_mem

/-- The differential of the inclusion of the zero Levi in the compact Cartan. -/
def zeroLeviToCompact : P.zeroLevi.lieAlgebra →ₗ[ℝ] γ.cartan.compactLie :=
  (Q.levi.lieInclusion.toLinearMap.comp (j).toLinearMap).codRestrict γ.cartan.compactLie
    h.zeroLevi_mem_compactLie

theorem zeroLevi_lie_zero (X Y : P.zeroLevi.lieAlgebra) : ⁅X,Y⁆ = 0 := by
  apply Subtype.ext
  exact sub_eq_zero.mpr (γ.cartan.commute _ (h.zeroLevi_mem_compactLie X).1 _
    (h.zeroLevi_mem_compactLie Y).1).eq

theorem zeroLevi_complex_lie_zero (X Y : P.zeroLevi.complexLieAlgebra) : ⁅X,Y⁆ = 0 := by
  induction X using TensorProduct.inductionOn with
  | add a b ha hb => rw [add_lie,ha,hb,zero_add]
  | tmul z x =>
    induction Y using TensorProduct.inductionOn with
    | add a b ha hb =>
      exact (lie_add (z ⊗ₜ[ℝ] x : P.zeroLevi.complexLieAlgebra) a b).trans
        ((congrArg₂ (· + ·) ha hb).trans (zero_add _))
    | tmul w y => rw [LieAlgebra.ExtendScalars.bracket_tmul,h.zeroLevi_lie_zero,TensorProduct.tmul_zero]

theorem character_exp_derived (X : P.zeroLevi.lieAlgebra)
    (hd : j X ∈ LieAlgebra.derivedSeries ℝ Q.levi.group.lieAlgebra 1) (s : ℝ) :
    (δ (P.zeroLevi.exp (s • X)) : ℂ) = 1 := by
  obtain ⟨χ,hχ,_,_,hdiff⟩ := h.2.2.2.2.2.2.2.2.2
  have he := h.2.2.2.2.2.2.2.2.1 _ hd (h.zeroLevi_mem_compactLie X)
  rw [hχ _ (γ.cartan.compactExp (s • h.zeroLeviToCompact X)) (exp_inclusion X s).symm,
    hdiff]
  change Complex.exp ((s : ℂ) * (γ.weight - γ.cartan.rhoParabolic γ.weight)
    (γ.cartan.ofReal ⟨Q.levi.lieInclusion (j X),(h.zeroLevi_mem_compactLie X).1⟩)) = 1
  rw [he,mul_zero,Complex.exp_zero]

theorem character_derivative_derived (X : P.zeroLevi.lieAlgebra)
    (hd : j X ∈ LieAlgebra.derivedSeries ℝ Q.levi.group.lieAlgebra 1)
    (v : (χ₀).toFrechet.Space) : lieDerivativeFrechet P.zeroLevi (χ₀).toFrechet X v = 0 := by
  have he (s : ℝ) : (χ₀).toFrechet.action (P.zeroLevi.exp (s • X)) v = v := by
    change (δ (P.zeroLevi.exp (s • X)) : ℂ) • v = v
    rw [h.character_exp_derived X hd,one_smul]
  apply HasLieDerivativeFrechet.lieDerivativeFrechet_eq
  simp only [HasLieDerivativeFrechet,he,sub_self,smul_zero]
  exact tendsto_const_nhds

end Langlands.RealReductive.VoganCharacterData.HasThetaStableData
