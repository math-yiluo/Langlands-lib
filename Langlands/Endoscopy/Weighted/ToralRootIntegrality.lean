import Langlands.Endoscopy.Weighted.RootBinaryTransport
import Langlands.Endoscopy.Weighted.SplitLeviLattice

/-! # Comparing root coordinates with their tangent lines over a valuation ring -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Geometry.Building SplitIntegralPinning GroupScheme.LocalSplitCell GroupScheme.Lie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 14000

namespace PinnedOrbit
variable {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (N : IntegralModel R K G)
local instance (A : Type u) [CommRing A] : IsAffineHom (Ga A).X.hom :=
  VectorGroup.isAffineHom_groupScheme _ 1

/-- Pull the integral Lie lattice back along the differential of a root map. -/
def rootParameterLattice (w : Ga K ⟶ G) : Submodule R K :=
  N.lieLattice.comap
    (((GenericLie.equiv R G).symm.toLinearMap.comp
      (LinearMap.toSpanSingleton K _ (targetMapLinear w K (gaEpsilon K)))).restrictScalars R)

omit [ValuationRing R] in
theorem mem_rootParameterLattice (w : Ga K ⟶ G) (s : K) :
    s ∈ rootParameterLattice N w ↔
    (GenericLie.equiv R G).symm (s • targetMapLinear w K (gaEpsilon K)) ∈ N.lieLattice := Iff.rfl

/-- The tangent of a model root parametrization is primitive over the
valuation ring, including when the valuation is not discrete. -/
theorem generic_root_primitive (u : Ga R ⟶ N.group) [Mono u.hom.hom] (s : K) :
    (GenericLie.equiv R G).symm
        (s • targetMapLinear (N.genericRootHom u) K (gaEpsilon K)) ∈ N.lieLattice ↔
      s ∈ (algebraMap R K).range := by
  rw [N.mem_lieLattice]
  constructor
  · rintro ⟨Y, hY⟩
    rcases ValuationRing.isInteger_or_isInteger R s with h | ⟨b, hb⟩
    · exact h
    by_cases hs : s = 0
    · exact ⟨0, by rw [map_zero, hs]⟩
    have hunit : IsUnit b := by
      by_contra hnu
      apply N.targetMap_ne_smul_of_mono u ((IsLocalRing.mem_maximalIdeal b).mpr hnu) Y
      apply N.lieMap_injective
      rw [N.lieMap_targetMap_gaEpsilon, map_smul, hY, map_smul, ← algebraMap_smul K b, hb,
        inv_smul_smul₀ hs]
    obtain ⟨d, rfl⟩ := hunit
    exact ⟨↑d⁻¹, by rw [map_units_inv, hb, inv_inv]⟩
  · rintro ⟨b, rfl⟩
    refine ⟨b • targetMapLinear u (CommRingCat.of R) (gaEpsilon (R := R) (CommRingCat.of R)), ?_⟩
    rw [map_smul, N.lieMap_targetMap_gaEpsilon, map_smul, algebraMap_smul]

/-- An equivariant root map sends a parameter to an integral point exactly
when its differential sends that parameter to the Lie lattice. -/
theorem rootPoint_iff_tangent (hN : IsReductive N.group)
    {I : Type u} [Fintype I] [DecidableEq I]
    (j : splitTorus (Spec (CommRingCat.of R)) I ⟶ N.group) (hj : IsClosedSubgroup j)
    (hmax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) j)
    (p : SplitPinning G) (e : splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I ≅ p.torus)
    (he : N.genericSplitTorusHom j = CommGroupScheme.groupHom e.hom ≫ p.inclusion)
    (a : p.rootIndex) (w : Ga K ⟶ G)
    (hw : VectorGroup.IsTorusEquivariant p.inclusion w (p.rootDatum.root a)) (s : K) :
    fieldRootPoint w s ∈ N.integralPoints ↔ s ∈ rootParameterLattice N w := by
  classical
  have := hN.isAffineHom
  have := hN.smooth
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  obtain ⟨J, P, hP, -⟩ := localSplitDataOfFibrewiseMaximalTorus R N.group hN I j hj hmax
  have hsq : N.genericSplitTorusHom j ≫ (Iso.refl G).hom =
      CommGroupScheme.groupHom e.hom ≫ p.inclusion := by simpa using he
  have hQ := (N.isRootDatumOf_genericSplitTorusHom j hP).torusTransport e (Iso.refl G) hsq
  obtain ⟨σ, hσ, -⟩ := rootDatumUniqueness K G p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus J p.rootIndex _ p.rootDatum hQ p.isRootDatum
  let β := σ.symm a
  have hroot : characterLattice.congr e (splitTorus.exponentCharacter _ I (P.root β)) =
      p.rootDatum.root a := by
    have h := congrFun hσ β
    simp only [Function.comp_apply, β, Equiv.apply_symm_apply, torusTransportRootDatum_root,
      CoordinateRootDatum.fieldRealization_root] at h
    exact h.symm
  obtain ⟨x, hx⟩ := LocalRootGroup.exists_rootParametrization hN j hmax hP β
  have hX := N.isRootParametrization_genericRootHom j hx
  rw [he] at hX
  rw [← hroot] at hw
  obtain ⟨c, hc⟩ := hX.exists_scalar_of_equivariant (P.ne_zero β) w
    (equivariant_of_isTorusEquivariant e p.inclusion hw)
  have : Mono x.hom.hom := hx.represents.1
  rw [mem_rootParameterLattice, hc, fieldRootPoint_scaleHom, IntegralModel.fieldRootPoint_genericRootHom,
    N.genericRootValue_mem_integralPoints_iff x hx.isClosedSubgroup,
    targetMap_scaleHom_comp_gaEpsilon, smul_smul, mul_comm s, generic_root_primitive]
end PinnedOrbit

namespace LocalLevi.ToralModel
open LocalGalois Facet
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
local notation "K" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)
variable {H : Subgroup (rationalPoints ((GroupScheme.baseChange
    (algebraBaseMap F (SeparableClosure F))).obj C.M))}
    {i : C.P.rootIndex} (N : KostantRootMaps.RootLift C.P.toSplitPinning H i)
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))

theorem upper_primitive (h : C.Integral) (hn : N.n ∈ A.splitModel.integralPoints) (s : K) :
    (GenericLie.equiv O _).symm (s • N.upperVector r) ∈ A.splitModel.lieLattice ↔
      s ∈ (algebraMap O K).range := by
  rw [N.upperVector_eq, ← map_smul, ← A.primitive h N.source]
  have he : ∀ y, (GenericLie.equiv O _).symm
      (adjoint _ K (AffineWeil.sectionsCoeffEquiv K _ N.n) y) =
      GenericLie.adjoint O N.n ((GenericLie.equiv O _).symm y) := by
    intro y
    rw [GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply]
  rw [he]
  constructor
  · intro hu
    have hv := A.splitModel.adjoint_mem_lieLattice (inv_mem hn) hu
    rwa [← GenericLie.adjoint_mul, inv_mul_cancel, GenericLie.adjoint_one] at hv
  · exact A.splitModel.adjoint_mem_lieLattice hn

theorem upper_integral_iff (h : C.Integral) (hn : N.n ∈ A.splitModel.integralPoints) (s : K) :
    fieldRootPoint (N.upperMap r) s ∈ A.splitModel.integralPoints ↔
      0 ≤ LocalField.algebraicExtensionAddValuation F K s := by
  classical
  obtain ⟨I, hI, j, φ, hj, hm, hφ⟩ := A.exists_splitTorus
  rw [PinnedOrbit.rootPoint_iff_tangent A.splitModel (A.reductive.baseChange _) j hj hm C.P.toSplitPinning
    (CommGroupScheme.isoOfGroupIso (T := splitTorus.commGroupScheme _ I) φ) hφ i _ (N.upper_weight r),
    PinnedOrbit.mem_rootParameterLattice]
  exact (A.upper_primitive N r h hn s).trans (integers_iff s).symm

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
