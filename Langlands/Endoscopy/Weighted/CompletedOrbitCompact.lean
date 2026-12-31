import Langlands.Endoscopy.Weighted.LocalCompletedOrbits
import Langlands.Endoscopy.Weighted.ReductionHaarProof
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # The common norm kernel in the completed chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.GaloisPointComparison Nonstandard Plancherel SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open scoped ValuativeRel CategoryTheory.MonObj RationalLie ENNReal

universe u v w r s t l
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

namespace LangSubgroup.RationalChart

/-- Any presentation of the fixed centralizer with its induced topology
identifies its largest compact subgroup with the compact transported from a
rational class. -/
theorem compact_from_range {G : Type u} [Group G] {S : LangSubgroup G} {J : Type u} [CommGroup J]
    {F : Type v} [Field F] {D : LieSumData.{v,w,r,s,t,l} F} {K : Subgroup D.G}
    {X : Type*} [MulAction G X] (P : S.RationalChart J D K X)
    [TopologicalSpace G] [IsTopologicalGroup G] (he : Topology.IsEmbedding P.extend)
    (hr : ∀ g, S.frob g = g → g ∈ P.extend.range) {c : D.C} (U : D.UnitCosets c)
    {H : Type*} [Group H] [TopologicalSpace H] (j : H →* J)
    (hj : Topology.IsEmbedding (P.embed.comp j)) (heq : j.range = P.rationalCenter)
    (A : Subgroup H) (hc : IsCompact (A : Set H))
    (hmax : ∀ B : Subgroup H, IsCompact (B : Set H) → B ≤ A) :
    P.transportedCompact U = A.map j := by
  have hle : P.transportedCompact U ≤ j.range := heq.symm ▸ P.transportedCompact_le U
  have hm := Subgroup.map_comap_eq_self hle
  refine le_antisymm (hm.ge.trans (Subgroup.map_mono (hmax _ ?_)))
    (P.compact_le he hr U _ ((Subgroup.map_le_range j A).trans heq.le) ?_)
  · rw [hj.isCompact_iff]
    change IsCompact ((P.embed ∘ j) '' ((P.transportedCompact U).comap j : Set H))
    rw [Set.image_comp]
    change IsCompact (P.embed '' (((P.transportedCompact U).comap j).map j : Set J))
    rw [hm]
    change IsCompact (P.embed '' (P.conjugate c '' (U.T : Set _)))
    rw [← Set.image_comp]
    exact U.compactT.image (P.conjugate_embedding he c).continuous
  · change IsCompact (P.embed '' (j '' (A : Set H)))
    rw [← Set.image_comp]
    exact hc.image hj.continuous

end LangSubgroup.RationalChart

namespace LocalLieFamily
open GeometricLie BaseChange.Unitary ValuativeRel
attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop upperAffine
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (b : RegularParameter π ρ S) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ C.G) (hi : (Lie.elementCentralizer C.G (U.ambientBaseVector b).toMul).IsRepresentedBy i)
    (Fr : Gal(SeparableClosure F/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F])

local notation "L" => CompletedField F
local notation "G₁" => baseChanged F L (LocalLevi.G C)
local notation "τ" => completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
private local instance : IsAffine (baseChanged F (CompletedField F) C.G).X.left :=
  isAffine_of_isAffineHom (baseChanged F (CompletedField F) C.G).X.hom
private local instance : TopologicalSpace (rationalPoints (baseChanged F (CompletedField F) C.G)) :=
  rationalPointTopology (CompletedField F) (baseChanged F (CompletedField F) C.G).X
private local instance : IsTopologicalGroup (rationalPoints (baseChanged F (CompletedField F) C.G)) := by
  have : LocallyOfFiniteType (G₁).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd C.G.X.hom (baseMap F L))
    infer_instance
  exact rationalPoint_isTopologicalGroup L G₁

/-- Scalar extension of the rational points of the full centralizer. -/
def centerExtension (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints T.toGrp →* upperPoints L T := rationalExtend F L T.toGrp

/-- Image of the largest compact subgroup of the rational torus. -/
def completedCompact (T : CommGroupScheme (Spec (CommRingCat.of F))) : Subgroup (upperPoints L T) :=
  (rationalCommonNormKernel T.toGrp).map (centerExtension T)

local notation "P" => CompletedTransport.chart (completedTransport U b i hi) Fr hFr

theorem rationalCenter_eq (hm : IsMaximalTorus i) :
    (P).rationalCenter = (centerExtension T).range := by
  have : IsClosedImmersion i.hom.hom.left := hm.2.1
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom i.hom.hom.left
  have : Smooth T.toGrp.X.hom := hm.1.smooth
  apply Subgroup.ext
  intro z
  change rationalConjugate F L C.G τ (upperMap L i z) = upperMap L i z ↔ _
  rw [upperMap_conjugate, (upperMap_injective L i hi.1).eq_iff]
  exact CompletedLie.group_fixed_iff Fr hFr T.toGrp z

theorem geometricCompact_eq_completed (hm : IsMaximalTorus i) (hs : U.Standard) :
    U.geometricCompact b P hs = completedCompact T := by
  have : IsClosedImmersion i.hom.hom.left := hm.2.1
  have : IsAffine T.X.left := isAffine_of_isAffineHom i.hom.hom.left
  have hj : Topology.IsEmbedding ((P).embed.comp (centerExtension T)) := by
    have he : ⇑((P).embed.comp (centerExtension T)) = (P).extend ∘ rationalPoints.map i := by
      funext z
      exact (rationalExtend_map F L i z).symm
    rw [he]
    exact ((U.completedTransport b i hi).embedding Fr hFr).comp
      (isClosedEmbedding_rationalPointMap F i.hom.hom).isEmbedding
  obtain ⟨_, _, hc, _, hmax⟩ := reductionHaar (LinearEquiv.refl ℤ _) hm.1
  exact (P).compact_from_range ((U.completedTransport b i hi).embedding Fr hFr)
    ((U.completedTransport b i hi).descends Fr hFr) (U.normalizedCosets b (U.distinguished b) hs)
    (centerExtension T) hj (U.rationalCenter_eq b i hi Fr hFr hm).symm _ hc
    (fun B hB => (hmax B hB).1)

theorem completed_volume (hm : IsMaximalTorus i) (hs : U.Standard)
    (χ : LeviClasses (U.y b) → ℂ) (a : U.OrbitCell b) :
    (U.localBlock b χ).ν a.1 ((U.localCells b χ).region a.1 a.2) =
      ((U.geometricLevel b P a).relIndex (completedCompact T) : ℝ≥0∞) := by
  rw [← U.geometricCompact_eq_completed b i hi Fr hFr hm hs]
  exact U.geometric_volume b P hs ((U.completedTransport b i hi).embedding Fr hFr)
    ((U.completedTransport b i hi).descends Fr hFr) χ a

end LocalLieFamily
end Langlands.Endoscopy.Weighted
