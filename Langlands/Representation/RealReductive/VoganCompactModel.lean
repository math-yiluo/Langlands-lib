import Langlands.Representation.RealReductive.PolynomialEnvelopeConjugation
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.CompactLieCompleteReducibility
import Langlands.Representation.RealReductive.VoganMaximalCompactTorus
import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence

/-! # The connected compact group as a real reductive group -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

theorem polynomialEnvelope_maximalCompact :
    R.polynomialEnvelope R.maximalCompact = R.maximalCompact := by
  apply le_antisymm _ (R.le_polynomialEnvelope _)
  intro g hg
  rw [mem_maximalCompact_iff_dagger_mul_self]
  exact R.mul_eq_one_polynomialEnvelope R.dagger.linear LinearMap.id
    (fun k hk => (R.mem_maximalCompact_iff_dagger_mul_self k).mp hk) hg

private def maximalCompactModel : RealReductiveGroup A R.maximalCompact :=
  let h : ∀ g ∈ R.maximalCompact, R.cartan g ∈ R.maximalCompact :=
    fun g hg => by rw [(R.mem_maximalCompact g).mp hg]; exact hg
  R.reductiveOfOpenEnvelope _ _ h h (R.le_polynomialEnvelope _) (by
    rw [polynomialEnvelope_maximalCompact]; simp)

/-- The inherited real reductive group structure on the identity component of `K`. -/
def compactModel : RealReductiveGroup A (Subgroup.connectedComponentOfOne R.maximalCompact) :=
  R.maximalCompactModel.identityComponent

local notation "C" => R.compactModel

theorem compactModel_toUnits (k : Subgroup.connectedComponentOfOne R.maximalCompact) :
    (C).toUnits k = R.toUnits (k : R.maximalCompact) := rfl

theorem compactModel_maximalCompact : (C).maximalCompact = ⊤ := by
  apply top_unique
  intro k _
  exact ((C).mem_maximalCompact_iff_dagger_mul_self k).mpr
    ((R.mem_maximalCompact_iff_dagger_mul_self _).mp (k : R.maximalCompact).property)

theorem compactModel_lieAlgebra : (C).lieAlgebra.toSubmodule = R.compactLieAlgebra := by
  rw [compactModel,identityComponent_lieAlgebra]
  rfl

theorem compactModel_realKAlgebra : (C).realKAlgebra = ⊤ := by
  apply top_unique
  intro X _
  have hx : X.val ∈ R.compactLieAlgebra := by rw [← compactModel_lieAlgebra]; exact X.property
  rw [compactLieAlgebra_eq_map_realKAlgebra] at hx
  obtain ⟨Y,hY,he⟩ := hx
  change Y.val = X.val at he
  change R.dagger X.val = -X.val
  rw [← he]
  exact R.mem_realKAlgebra.mp hY

private def toCompactModel : R.realKAlgebra →ₗ⁅ℝ⁆ (C).lieAlgebra where
  toFun X := ⟨X.val.val,by
    change X.val.val ∈ (C).lieAlgebra.toSubmodule
    rw [compactModel_lieAlgebra,compactLieAlgebra_eq_map_realKAlgebra]
    exact ⟨X.val,X.property,rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- Identify the Lie algebra of the connected compact model with the real compact algebra. -/
def compactModelReal : (C).lieAlgebra ≃ₗ⁅ℝ⁆ R.realKAlgebra := by
  refine (LieEquiv.ofBijective R.toCompactModel ⟨fun X Y h => Subtype.ext
    (Subtype.ext (congrArg (fun z : (C).lieAlgebra => z.val) h)),?_⟩).symm
  intro X
  have hx : X.val ∈ (C).lieAlgebra.toSubmodule := X.property
  rw [compactModel_lieAlgebra,compactLieAlgebra_eq_map_realKAlgebra] at hx
  obtain ⟨Y,hY,he⟩ := hx
  exact ⟨⟨Y,hY⟩,Subtype.ext he⟩

theorem compactModelReal_val (X : (C).lieAlgebra) :
    (R.compactModelReal X).val.val = X.val :=
  congrArg Subtype.val (R.compactModelReal.symm_apply_apply X)

private def compactModelBaseChange : (C).complexLieAlgebra ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] R.realKAlgebra) :=
  { R.compactModelReal.toLinearEquiv.baseChange ℝ ℂ _ _ with
    map_lie' {X Y} := by
      let e := R.compactModelReal.toLinearEquiv.baseChange ℝ ℂ _ _
      let f := LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) R.compactModelReal.toLieHom
      have he (Z : (C).complexLieAlgebra) : e Z = f Z := by
        induction Z using TensorProduct.inductionOn with
        | tmul a Z => rfl
        | add Z W hZ hW => rw [map_add, map_add, hZ, hW]
      change e ⁅X, Y⁆ = ⁅e X, e Y⁆
      rw [he, he, he, LieHom.map_lie] }

/-- Complex Lie algebra of the connected compact model in the original group. -/
def compactModelComplex : (C).complexLieAlgebra ≃ₗ⁅ℂ⁆ R.kAlgebra :=
  R.compactModelBaseChange.trans R.kAlgebraComplexificationEquiv

theorem compactModelComplex_tmul (a : ℂ) (X : (C).lieAlgebra) :
    R.compactModelComplex (a ⊗ₜ[ℝ] X) = R.compactTmul a (R.compactModelReal X) := rfl

theorem exists_compactModel_cartan (X : R.realKAlgebra) :
    ∃ T : LieSubalgebra ℝ (C).lieAlgebra, (C).IsCompactCartan T ∧
      R.compactModelReal.symm X ∈ T := by
  obtain ⟨H,_,hH,hX⟩ := R.exists_compact_cartan {X} (by simp)
  refine ⟨H.map R.compactModelReal.symm.toLieHom,
    ⟨LieSubalgebra.isCartanSubalgebra_map R.compactModelReal.symm H,?_⟩,
    ⟨X,hX X rfl,rfl⟩⟩
  rw [compactModel_realKAlgebra]
  exact le_top

end Langlands.RealReductive.RealReductiveGroup
