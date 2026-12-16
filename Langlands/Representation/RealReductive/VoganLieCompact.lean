import Langlands.Representation.RealReductive.VoganLieHermitian
import Langlands.Representation.RealReductive.ZuckermanHaarForm
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.Archimedean.GKModulePi

/-! # Compact Lie algebra actions on smooth compact-finite vectors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Archimedean HarishChandraPair RealReductiveGroup Zuckerman
open scoped InnerProductSpace ComplexConjugate TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w

/-- The complexified compact Lie algebra of a compatible pair acts locally
finitely on every module for that pair. -/
theorem compact_locallyFinite {K : Type v} [Group K] [TopologicalSpace K]
    {L : Type u} [LieRing L] [LieAlgebra ℂ L] {W : Type w} [AddCommGroup W] [Module ℂ W]
    {P : HarishChandraPair K L} {ρ : Representation ℂ K W} {π : L →ₗ⁅ℂ⁆ Module.End ℂ W}
    (hP : P.IsCompatible) (h : P.IsGKModule ρ π) : LocallyFinite (π.comp P.kAlgebra.incl) := by
  intro v
  let D := FiniteVectors.orbitSubrepresentation ρ v
  refine ⟨D.toSubmodule,h.1 v,FiniteVectors.self_mem_orbitSpan ρ v,?_⟩
  intro x w hw
  exact FiniteVectors.orbitSpan_le ρ w D hw (IsGKModule.lie_mem_orbitSpan hP h x.2 w)

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
  (π : HilbertRepresentation.{v,w} G)

/-- The Harish-Chandra space regarded as a subspace of the Hilbert space,
with its induced norm and inner product. -/
abbrev hilbertSubspace : Submodule ℂ π.Space := harishChandraSpace R π.toFrechet

/-- The canonical infinitesimal action, with the ambient Hilbert space explicit. -/
abbrev hilbertLie : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (hilbertSubspace R π) :=
  harishChandraLieAction R π.toFrechet

theorem hilbertLie_locallyFinite : LocallyFinite ((hilbertLie R π).comp R.kAlgebra.incl) :=
  compact_locallyFinite R.harishChandraPair_isCompatible
    (isHarishChandraModuleOf_harishChandra R π.toFrechet).2.2

variable {π}

private theorem inner_lie (hu : π.IsUnitary) (X : R.complexLieAlgebra)
    (v w : hilbertSubspace R π) :
    ⟪v,hilbertLie R π X w⟫_ℂ = -⟪hilbertLie R π (R.complexLieConj X) v,w⟫_ℂ := by
  induction X using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,inner_add_right,
      inner_add_left,hx,hy,neg_add]
  | tmul a Y =>
    have h := isHarishChandraModuleOf_harishChandra R π.toFrechet
    have he : ⟪hilbertLie R π ((1 : ℂ) ⊗ₜ[ℝ] Y) v,w⟫_ℂ +
        ⟪v,hilbertLie R π ((1 : ℂ) ⊗ₜ[ℝ] Y) w⟫_ℂ = 0 :=
      inner_add_inner_eq_zero_of_hasLieDerivativeFrechet hu
        (hasLieDerivativeFrechet_dπ h Y v) (hasLieDerivativeFrechet_dπ h Y w)
    have eq (c : ℂ) : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [complexLieConj_tmul,eq a,eq (conj a),map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,inner_smul_right,inner_smul_left,Complex.conj_conj,
      eq_neg_of_add_eq_zero_right he,mul_neg]

/-- The unitary form on the compact restriction of a Hilbert representation. -/
def compactUnitaryForm (hu : π.IsUnitary) :
    UnitaryForm ((hilbertLie R π).comp R.kAlgebra.incl) where
  bar := compactConj R
  involutive := compactConj_involutive
  bracket := compactConj_bracket
  inner_action x := inner_lie R hu x.val

theorem hilbertLie_hasDisjointSubspaces (hu : π.IsUnitary) :
    HasDisjointSubspaces ((hilbertLie R π).comp R.kAlgebra.incl) :=
  (compactUnitaryForm R hu).hasDisjointSubspaces (hilbertLie_locallyFinite R π)

end Langlands.RealReductive.VoganLieResolution
