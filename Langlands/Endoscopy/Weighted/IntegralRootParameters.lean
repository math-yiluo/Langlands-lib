import Langlands.Endoscopy.Weighted.FacetHyperspecialSimpleLift
import Langlands.Endoscopy.Weighted.FacetHyperspecialRootLines
import Langlands.Endoscopy.Weighted.IntegralRootDescent

/-! # Integral parameters in the root groups of a primitive pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Geometry.Building GroupScheme.LocalSplitCell GroupScheme.Lie
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie GroupScheme.Lie.FieldLie

universe i x y u g
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

namespace PinnedOrbit
variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]

/-- A root coordinate sends every scalar in the base ring to a model point. -/
def IntegralParameters (N : IntegralModel R K G) (w : Ga K ⟶ G) : Prop :=
  ∀ t ∈ (algebraMap R K).range, SplitIntegralPinning.fieldRootPoint w t ∈ N.integralPoints

/-- On a root line, one integral value gives all of its integral multiples. -/
theorem integral_multiples (N : IntegralModel R K G) (hN : IsReductive N.group)
    {I : Type u} [Fintype I] [DecidableEq I]
    (j : splitTorus (Spec (CommRingCat.of R)) I ⟶ N.group) (hj : IsClosedSubgroup j)
    (hmax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) j)
    (p : SplitPinning G) (e : splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I ≅ p.torus)
    (he : N.genericSplitTorusHom j = CommGroupScheme.groupHom e.hom ≫ p.inclusion)
    (a : p.rootIndex) (w : Ga K ⟶ G)
    (hw : VectorGroup.IsTorusEquivariant p.inclusion w (p.rootDatum.root a))
    {t : K} (ht : SplitIntegralPinning.fieldRootPoint w t ∈ N.integralPoints)
    (z : R) : SplitIntegralPinning.fieldRootPoint w (t * algebraMap R K z) ∈ N.integralPoints := by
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
  rw [hc, fieldRootPoint_scaleHom, IntegralModel.fieldRootPoint_genericRootHom,
    N.genericRootValue_mem_integralPoints_iff x hx.isClosedSubgroup] at ht ⊢
  rw [← mul_assoc]
  exact (algebraMap R K).range.mul_mem ht ⟨z, rfl⟩

theorem kostant_integralParameters (N : IntegralModel R K G) (hN : IsReductive N.group)
    {I : Type u} [Fintype I] [DecidableEq I]
    (j : splitTorus (Spec (CommRingCat.of R)) I ⟶ N.group) (hj : IsClosedSubgroup j)
    (hmax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) j)
    (p : SplitPinning G) (e : splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I ≅ p.torus)
    (he : N.genericSplitTorusHom j = CommGroupScheme.groupHom e.hom ≫ p.inclusion)
    (h2 : (2 : K) ≠ 0) (r : KostantRootMaps p (fun _ => 1)) (a : p.base.support)
    (hprim : ∀ z : K, (GenericLie.equiv R G).symm (z • p.pinning.rootVector a) ∈ N.lieLattice ↔
      z ∈ (algebraMap R K).range) :
    IntegralParameters N (r.pos a) ∧ IntegralParameters N (r.neg a) := by
  obtain ⟨hp, hn⟩ := kostantRootPoints_mem_integralPoints N hN j hj hmax p e he h2 r a hprim
  constructor
  · rintro _ ⟨z, rfl⟩
    simpa only [one_mul] using integral_multiples N hN j hj hmax p e he a _ (r.pos_weight a) hp z
  · have hw := r.neg_weight a
    rw [neg_root_eq a] at hw
    rintro _ ⟨z, rfl⟩
    simpa only [map_neg, neg_one_mul, neg_neg] using
      integral_multiples N hN j hj hmax p e he _ _ hw hn (-z)

end PinnedOrbit

namespace GeometricLie

/-- Interpret a rational point over the extension field as a coefficient point. -/
def overField {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) ≃* Points K G :=
  (AffineWeil.sectionsCoeffEquiv K _).trans (Lie.affineBaseChangeEquiv F K G K)

end GeometricLie

namespace Facet
open LocalGalois LocalGalois.Separable GeometricLie

attribute [local instance] affineBaseChange splitNormedField splitUltrametric splitComplete
  splitHasExtension splitIntegerAlgebra splitScalarTower splitHenselian

variable {D : BasedDatum.{i,x,y}} {S : Set D.I}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type g} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {C : LocalLevi π ρ S}

local notation "K" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

theorem integralDirection_of_parameters {w : Ga K ⟶ extG C.G}
    (h : PinnedOrbit.IntegralParameters (C.B.baseChange O K) w) :
    IntegralDirection C.B (fun t => overField K C.G (SplitIntegralPinning.fieldRootPoint w t)) := by
  intro t ht X
  obtain ⟨Y, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv F K C.G K).surjective X
  have hm := LocalLevi.adjoint_mem_geometricLattice_iff C O integers_iff
    (h t ((integers_iff t).mp ht)) Y
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint] at hm
  exact hm

theorem TestPinning.integralDirections (hC : C.Integral) (a : TestPinning C)
    (h2 : (2 : K) ≠ 0) (j : a.p.base.support) :
    IntegralDirection C.B (fun t => overField K C.G (SplitIntegralPinning.fieldRootPoint
      (a.m.pos j) t)) ∧
    IntegralDirection C.B (fun t => overField K C.G (SplitIntegralPinning.fieldRootPoint
      (a.m.neg j) t)) := by
  classical
  obtain ⟨I, hI, jt, φ, hjc, hmax, hφ⟩ := exists_integralSplitTorus C hC a
  have hN : IsReductive (C.B.baseChange O K).group :=
    (C.B.isReductive_of_reductive_localField C.redG C.special).baseChange _
  have hprim (z : K) : (GenericLie.equiv O _).symm (z • a.p.pinning.rootVector j) ∈
      (C.B.baseChange O K).lieLattice ↔ z ∈ (algebraMap O K).range := by
    have h := a.primitive j z
    rw [← map_smul, mem_geometricLattice_iff_split, integers_iff, LocalModel.extendedLie,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
    exact h
  obtain ⟨hp, hn⟩ := PinnedOrbit.kostant_integralParameters (C.B.baseChange O K) hN jt hjc hmax
    a.p.toSplitPinning (CommGroupScheme.isoOfGroupIso (T := splitTorus.commGroupScheme _ I) φ)
    (by exact hφ) h2 a.m j hprim
  exact ⟨integralDirection_of_parameters hp, integralDirection_of_parameters hn⟩

end Facet
end Langlands.Endoscopy.Weighted
