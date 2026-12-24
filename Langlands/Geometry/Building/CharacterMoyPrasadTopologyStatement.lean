import Langlands.Geometry.Building.KPMoyPrasadModelStatements
import Langlands.BruhatTits.IntegralModels.PositiveProPStatement
import Langlands.BruhatTits.IntegralModels.DepthZeroReduction

/-! # Topology and jumps of the character-defined Moy–Prasad filtration -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology

namespace Langlands.Geometry.Building

/-- Properties of a pair of weak and strict depth families in a topological group.
The parahoric is the depth-zero weak term. -/
structure HasMoyPrasadTopology {A : Type u} [Group A] [TopologicalSpace A]
    (p : ℕ) (J Jplus : ℝ≥0 → Subgroup A) : Prop where
  antitone : Antitone J
  antitonePlus : Antitone Jplus
  mem_plus : ∀ (r : ℝ≥0) (g : A), g ∈ Jplus r ↔ ∃ s > r, g ∈ J s
  isOpen : ∀ r, IsOpen (J r : Set A)
  isCompact : ∀ r, IsCompact (J r : Set A)
  isOpenPlus : ∀ r, IsOpen (Jplus r : Set A)
  isCompactPlus : ∀ r, IsCompact (Jplus r : Set A)
  basis : (𝓝 (1 : A)).HasBasis (fun _ : ℝ≥0 => True) (fun r => (J r : Set A))
  basisPlus : (𝓝 (1 : A)).HasBasis (fun _ : ℝ≥0 => True) (fun r => (Jplus r : Set A))
  finite_jumps : ∀ b, {r | r ≤ b ∧ J r ≠ Jplus r}.Finite
  right_const : ∀ r, ∃ t > r, ∀ s, r < s → s ≤ t → J s = Jplus r
  left_const : ∀ r, 0 < r → ∃ t < r, ∀ s, t < s → s ≤ r → J s = J r
  normal : ∀ r, ((J r).subgroupOf (J 0)).Normal
  normalPlus : ∀ r, ((Jplus r).subgroupOf (J 0)).Normal
  proP : ∀ r, 0 < r → IsProPSubgroup p (J r)
  proPPlus : ∀ r, IsProPSubgroup p (Jplus r)

private instance characterTopologyAffineHom {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- The classical filtration on rational points, computed by intersection over
`F^ur` using any special-torus apartment lift. Depths use the valuation of `F`. -/
def CharacterMoyPrasadTopologyStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G), P.SatisfiesApartmentAxioms →
    ∀ (t : P.UnramifiedComparisonTorus) (L : t.ApartmentLift) (x : P.Apartment),
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let U := L.buildingData.moyPrasad L.centralizer_isTorus (L.e x)
    let extK := rationalExtend F (UnramifiedClosure F) G
    let J := fun r => (U r).comap extK
    let Jplus := fun r => (⨆ (s : ℝ≥0) (_ : r < s), U s).comap extK
    J 0 = P.parahoricAt x ∧
    HasMoyPrasadTopology (ringChar 𝓀[F]) J Jplus ∧
    (∃ (D : RelativeComponentModelData ↥𝒪[F] F G) (Q : SpecialFibreQuotientData D),
      D.neutral.baseChangeUnramified.integralPoints = U 0 ∧ Q.IsReductiveQuotient) ∧
    ∀ (D : RelativeComponentModelData ↥𝒪[F] F G) (Q : SpecialFibreQuotientData D),
      D.neutral.baseChangeUnramified.integralPoints = U 0 → Q.IsReductiveQuotient →
        D.neutral.integralPoints = J 0 ∧ Q.positivePoints = Jplus 0 ∧
        Q.parahoricReduction.ker = (Jplus 0).subgroupOf D.neutral.integralPoints

end Langlands.Geometry.Building
