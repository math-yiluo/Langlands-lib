import Langlands.Ngo.Hitchin.NormalizationMultidegree
import Langlands.Ngo.Hitchin.LineDegreeDescent
import Langlands.AlgebraicGeometry.ConnectedLocallyNoetherianDomainStalksIntegralProof
import Langlands.AlgebraicGeometry.EtaleLocalDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import WeilConjectures.AlgebraicGeometry.Curve.GenericModelAux
import WeilConjectures.AlgebraicGeometry.Curve.NormalSmooth

/-! # Geometry of the components used for multidegree -/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.SchemeFiberGeometry
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin.Multidegree

variable {X Z : Scheme.{u}}

/-- The dimension bound includes the empty pure curve. -/
theorem curve_dim_le (hd : HasPureDimension X 1) : topologicalKrullDim X ≤ 1 := by
  rw [topologicalKrullDim_eq_iSup_irreducibleComponents]
  exact iSup_le fun C => by simpa using (hd C.1 C.2).le

/-- The points omitted by a dense open of a Noetherian pure curve are finite. -/
theorem finite_compl [IsNoetherian X] (hd : HasPureDimension X 1) (U : X.Opens)
    (hu : Dense (U : Set X)) : (U : Set X)ᶜ.Finite :=
  finite_compl_of_dense_of_topologicalKrullDim_le_one (curve_dim_le hd) hu U.isOpen

private theorem one_le_dim [Nonempty X] (hd : HasPureDimension X 1) :
    1 ≤ topologicalKrullDim X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [topologicalKrullDim_eq_iSup_irreducibleComponents]
  refine le_iSup_of_le
    (⟨_, irreducibleComponent_mem_irreducibleComponents x⟩ : irreducibleComponents X) ?_
  simpa using (hd _ (irreducibleComponent_mem_irreducibleComponents x)).ge

variable {k : Type u} [Field k] [IsLocallyNoetherian Z]

/-- Each connected component meets the open over which normalization is an isomorphism.
The intersection is étale over the original curve, so it has dimension one. -/
theorem component_dim (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hd : HasPureDimension X 1) {ξ : Z ⟶ X} (hξ : IsCurveNormalization ξ)
    (c : _root_.ConnectedComponents Z) : topologicalKrullDim (componentScheme Z c) = 1 := by
  obtain ⟨hfin, _, U, _, hpre, hi⟩ := hξ
  apply le_antisymm
  · exact (componentι Z c).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      ((topologicalKrullDim_le_of_isIntegralHom ξ).trans (curve_dim_le hd))
  let V := ξ ⁻¹ᵁ U
  let W := (componentι Z c) ⁻¹ᵁ V
  have hw : Dense (W : Set (componentScheme Z c)) :=
    hpre.preimage (componentι Z c).isOpenEmbedding.isOpenMap
  have : Nonempty W.toScheme := hw.nonempty.to_subtype
  have hdW : HasPureDimension W.toScheme 1 :=
    hd.of_etale k p ((componentι Z c ∣_ V) ≫ (ξ ∣_ U) ≫ U.ι)
  exact (one_le_dim hdW).trans W.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- The component inclusions of a locally Noetherian scheme are closed immersions. -/
theorem component_closed (c : _root_.ConnectedComponents Z) :
    IsClosedImmersion (componentOpen Z c).ι := by
  apply IsClosedImmersion.of_isPreimmersion
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [Scheme.Opens.range_ι, componentOpen_mk]
  exact isClosed_connectedComponent

/-- The actual component schemes on which the normalization multidegree is evaluated
are integral smooth proper curves. -/
theorem component_geometry [IsAlgClosed k] (Y : Over (Spec (.of k))) [IsProper Y.hom]
    (hd : HasPureDimension Y.left 1) {ξ : Z ⟶ Y.left} (hξ : IsCurveNormalization ξ)
    (c : _root_.ConnectedComponents Z) :
    IsIntegral (componentScheme Z c) ∧ IsProper ((componentOpen Z c).ι ≫ ξ ≫ Y.hom) ∧
    topologicalKrullDim (componentScheme Z c) ≤ 1 ∧
    SmoothOfRelativeDimension 1 ((componentOpen Z c).ι ≫ ξ ≫ Y.hom) := by
  have : IsFinite ξ := hξ.1
  have : IsNormal Z := hξ.2.1
  have hn : IsNormal (componentScheme Z c) := isNormal_open _
  have : IsClosedImmersion (componentOpen Z c).ι := component_closed c
  have hdim := component_dim Y.hom hd hξ c
  refine ⟨connectedLocallyNoetherianDomainStalksIntegral _ inferInstance inferInstance
    hn.stalk_isDomain, inferInstance, hdim.le, ?_⟩
  exact smoothOfRelativeDimension_one_of_isIntegrallyClosed_stalk _
    (fun x => ⟨hn.stalk_isDomain x, hn.stalk_normal x⟩) hdim

variable [IsAlgClosed k] (Y : Over (Spec (.of k))) [IsProper Y.hom]
  (hd : HasPureDimension Y.left 1) {ξ : Z ⟶ Y.left} (hξ : IsCurveNormalization ξ)

/-- Multidegree on line bundle classes modulo connected families, formed by
pullback to the individual normalization components. -/
noncomputable def normalizationDegreeHom :
    lineComponents Y →+ (_root_.ConnectedComponents Z → ℤ) :=
  AddMonoidHom.pi fun c => by
    have h := component_geometry Y hd hξ c
    have := h.1
    have : IsProper (((componentOpen Z c).ι ≫ ξ) ≫ Y.hom) := by
      rw [Category.assoc]
      exact h.2.1
    exact componentDegree Y ((componentOpen Z c).ι ≫ ξ) h.2.2.1

theorem normalizationDegreeHom_apply (a : Picard.Group Y.left) (c : _root_.ConnectedComponents Z)
    [IsIntegral (componentScheme Z c)] [IsProper ((componentOpen Z c).ι ≫ ξ ≫ Y.hom)]
    (hdim : topologicalKrullDim (componentScheme Z c) ≤ 1) :
    normalizationDegreeHom Y hd hξ (lineClass Y a) c =
      degreeHom ((componentOpen Z c).ι ≫ ξ ≫ Y.hom) hdim
        (Group.pullback ((componentOpen Z c).ι ≫ ξ) a) := by
  have : IsProper (((componentOpen Z c).ι ≫ ξ) ≫ Y.hom) := by
    rw [Category.assoc]
    infer_instance
  change componentDegree Y ((componentOpen Z c).ι ≫ ξ) hdim (lineClass Y a) = _
  rw [componentDegree_apply]
  congr 2

theorem normalizationDegreeHom_classOf (L : LineBundle Y.left) :
    normalizationDegreeHom Y hd hξ (lineClass Y L.classOf) =
      normalizationMultidegree Y ξ L := by
  funext c
  obtain ⟨hi, hp, hdim, _⟩ := component_geometry Y hd hξ c
  rw [normalizationDegreeHom_apply Y hd hξ _ _ hdim, Group.pullback_lineBundle_classOf,
    degreeHom_classOf]
  rfl

end Langlands.Ngo.Hitchin.Multidegree
