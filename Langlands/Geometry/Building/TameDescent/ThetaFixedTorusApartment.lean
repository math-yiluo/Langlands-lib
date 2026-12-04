import Langlands.BruhatTits.IntegralModels.UnramifiedFullModelConstruction
import Langlands.BruhatTits.IntegralModels.UnramifiedPairTorusImages
import Langlands.Geometry.Building.ResidueMaximalTorusApartment
import Langlands.Geometry.Building.UnramifiedFiniteVertexFixerAssembly
import Langlands.Geometry.Building.UnramifiedVertexMaximalBoundedProof
import Langlands.Geometry.Building.TameDescent.FiniteGroupChartAction
import Langlands.Geometry.Building.TameDescent.ThetaInvariantMetric
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.IntegralModel.FiniteIndexEnlargementProof
import Langlands.GroupScheme.IntegralModel.MaximalBoundedConstruction
import Langlands.GroupScheme.IntegralModel.SmoothIntersectionConstruction
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Torus.HenselianContainingMaximal
import Langlands.GroupScheme.Torus.StrictHenselianRelativeSplit

/-! # A fixed point in an apartment containing a pointwise-fixed torus -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

theorem IsFixedPointRepresentation.comp_aut_eq {B : Scheme.{u}} {C H : GroupScheme B}
    {Θ : Type u} [Group Θ] {θ : Θ →* Aut H} {c : C ⟶ H}
    (hc : IsFixedPointRepresentation θ c) (t : Θ) : c ≫ (θ t).asIso.hom = c := by
  apply hom_ext_points
  intro T x
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact ((hc.2 T (x ≫ c.hom.hom)).mp ⟨x, rfl⟩) t

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    (B : BuildingData F H)
    {S : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}

local notation "R" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "κ" => IsLocalRing.ResidueField R

private theorem mem_neutral_implies_fix (D : RelativeComponentModelData R K H)
    {x : B.Apartment}
    (hD : D.full.integralPoints = characterValuationKernel (valuation F) H ⊓
      B.pointwiseFixer (B.apartmentMap '' ({x} : Set B.Apartment)))
    {g : rationalPoints H} (hg : g ∈ D.neutral.integralPoints) :
    g • B.apartmentMap x = B.apartmentMap x := by
  rw [← D.neutralPoints_eq] at hg
  have hg' := D.neutralPoints_le_full hg
  rw [hD] at hg'
  exact B.apartment.mem_pointwiseFixer.mp hg'.2 _ ⟨x, Set.mem_singleton x, rfl⟩

set_option maxHeartbeats 1500000 in
/-- A split torus whose units fix an apartment point lies in the maximal
split torus of a translated apartment through the same building point. -/
theorem exists_translatedApartment_of_unitFixed_splitTorus
    (i : S.toGrp ⟶ H) (hi : IsSplitSubtorus i) (x : B.ReducedBuilding)
    (hx : ∀ s ∈ characterValuationKernel (valuation F) S.toGrp,
      rationalPoints.map i s • x = x) :
    ∃ (g : rationalPoints H) (f : S ⟶ B.S) (a : B.Apartment),
      CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = i ∧
      g • B.apartmentMap a = x := by
  let : IsDiscreteValuationRing R := fixedFieldIntegersIsDVR_of_valuesFromBase F
    (fixedFieldValuesFromBase F)
  let : HenselianLocalRing R := fixedFieldIntegersIsHenselian F
  let : Algebra 𝓀[F] κ := (residueToFixedField F).toAlgebra
  let : IsAlgClosed κ := (fixedFieldResidueIsAlgClosure F).1
  obtain ⟨g₀, a, rfl⟩ := B.exists_smul_apartmentMap x
  let i₀ := i ≫ (H.innerIso g₀⁻¹).hom
  have hi₀ : IsSplitSubtorus i₀ := ⟨hi.1, hi.2.comp_iso (H.innerIso g₀⁻¹)⟩
  have hfix₀ (s : rationalPoints S.toGrp)
      (hs : s ∈ characterValuationKernel (valuation F) S.toGrp) :
      rationalPoints.map i₀ s • B.apartmentMap a = B.apartmentMap a := by
    have h := hx s hs
    change rationalPoints.map i s • (g₀ • B.apartmentMap a) = g₀ • B.apartmentMap a at h
    show rationalPoints.map (i ≫ (H.innerIso g₀⁻¹).hom) s • B.apartmentMap a = B.apartmentMap a
    rw [rationalPoints.map_comp_apply, rationalPoints_map_innerIso,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [inv_inv, mul_smul, mul_smul, h, inv_smul_smul]
  obtain ⟨D, hD'⟩ := exists_relativeComponentModelData_of_vertexInputs
    vertexOneStabilizerMaximalBounded finiteVertexFixerApproximation
    maximalBoundedIntegralModel IntegralModel.smoothIntersection
    IntegralModel.finiteIndexEnlargement F H B 1 ({a} : Set B.Apartment)
      (Set.singleton_nonempty a) (fun f => by rw [Set.image_singleton]; exact bddAbove_singleton)
  have hD : D.full.integralPoints = characterValuationKernel (valuation F) H ⊓
      B.pointwiseFixer (B.apartmentMap '' ({a} : Set B.Apartment)) := by
    simpa only [one_smul] using hD'
  have hbound : (characterValuationKernel (valuation F) S.toGrp).map
      (rationalPoints.map i₀) ≤ D.full.integralPoints := by
    rw [hD]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨IntegerValuation.map_mem_characterValuationKernel (valuation F) i₀ hs, ?_⟩
    change rationalPoints.map i₀ s ∈
      B.apartment.pointwiseFixer (B.apartmentMap '' ({a} : Set B.Apartment))
    apply B.apartment.mem_pointwiseFixer.mpr
    rintro _ ⟨z, hz, rfl⟩
    rw [Set.mem_singleton_iff.mp hz]
    exact hfix₀ s hs
  obtain ⟨T, j, e, hT, hj, he⟩ :=
    IntegralModel.SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_bounded
      D.full (valuation F) (SpecialTorusIntegralModel.valuation_units_eq_one F)
      i₀ hi₀.1 hi₀.2 hbound
  let A : IntegralSplitTorusData D.full i₀ := ⟨T, hT, j, e, he⟩
  let N := A.factorNeutral D
  have hNclosed := A.factorNeutral_isClosedSubgroup D hj
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  let : ConnectedSpace D.neutral.specialFibre.X.left :=
    D.neutral.hasConnectedSpecialFibre_of_hasConnectedFibres D.neutral_connectedFibres
  have : ConnectedSpace
      ((GroupScheme.baseChange (Spec.algebraMap R κ)).obj D.neutral.group).X.left := by
    change ConnectedSpace D.neutral.specialFibre.X.left
    infer_instance
  let L := HenselianTorusLifting.containingMaximalData
    (k := κ) IsLocalRing.residue_surjective N.inclusion N.isSplit hNclosed
  have hL : IsSplitTorus L.torus.toGrp := L.relativeTorus.isSplitTorus_of_isSepClosed R
  let A₀ := unramifiedIntegralSplitTorusData B D.full {a} hD
  have hA₀ := unramifiedIntegralSplitTorusData_isClosedSubgroup B D.full {a} hD
  have hb₀ := (A₀.factorNeutral D).map_characterValuationKernel_le_integralPoints
    (valuation_le_one_iff_mem_range (F := F)) (A₀.factorNeutral_isClosedSubgroup D hA₀)
  obtain ⟨_, g, hg, e₀, he₀⟩ :=
    D.neutral.exists_integralPoint_conjugacy_of_bounded_residueMaximal
      (valuation F) (SpecialTorusIntegralModel.valuation_units_eq_one F)
      L.inclusion B.isConnectedReductive B.isMaximalSplitTorus hb₀ hL L.residueMaximal
  let β := GroupScheme.baseChange (Spec.algebraMap R K)
  let jL : (CommGroupScheme.baseChange (Spec.algebraMap R K)).obj N.torus ⟶
      (CommGroupScheme.baseChange (Spec.algebraMap R K)).obj L.torus :=
    Additive.ofMul (β.map L.subtorusHom)
  let fK := N.genericIso.inv ≫ jL
  have hfK : CommGroupScheme.groupHom fK ≫ D.neutral.genericTorusMap L.torus L.inclusion = i₀ := by
    change (CommGroupScheme.groupHom N.genericIso.inv ≫ β.map L.subtorusHom) ≫
      β.map L.inclusion ≫ D.neutral.genericIso.hom = i₀
    rw [Category.assoc, ← Category.assoc (β.map L.subtorusHom), ← Functor.map_comp, L.contains]
    change CommGroupScheme.groupHom N.genericIso.inv ≫ D.neutral.genericHom N.inclusion = i₀
    rw [N.generic_comm, ← Category.assoc]
    change CommGroupScheme.groupHom (N.genericIso.inv ≫ N.genericIso.hom) ≫ i₀ = i₀
    rw [Iso.inv_hom_id]
    exact Category.id_comp _
  refine ⟨g₀ * g, fK ≫ e₀.inv, a, ?_, ?_⟩
  · rw [innerIso_mul_hom, ← Category.assoc B.i, he₀]
    change (CommGroupScheme.groupHom fK ≫ CommGroupScheme.groupHom e₀.inv) ≫
      (CommGroupScheme.groupHom e₀.hom ≫ D.neutral.genericTorusMap L.torus L.inclusion) ≫
        (H.innerIso g₀).hom = i
    change CommGroupScheme.groupHom fK ≫
      (CommGroupScheme.groupHom (e₀.inv ≫ e₀.hom) ≫
        D.neutral.genericTorusMap L.torus L.inclusion) ≫ (H.innerIso g₀).hom = i
    rw [Iso.inv_hom_id]
    change CommGroupScheme.groupHom fK ≫
      (𝟙 _ ≫ D.neutral.genericTorusMap L.torus L.inclusion) ≫ (H.innerIso g₀).hom = i
    rw [Category.id_comp, ← Category.assoc, hfK]
    show (i ≫ (H.innerIso g₀⁻¹).hom) ≫ (H.innerIso g₀).hom = i
    rw [Category.assoc, ← innerIso_mul_hom, mul_inv_cancel, innerIso_one_hom, Category.comp_id]
  · rw [mul_smul, mem_neutral_implies_fix B D hD hg]

variable {Θ : Type u} [Group Θ] {θ : Θ →* Aut H}
    {ρ : Θ →* Equiv.Perm B.ReducedBuilding}

set_option maxHeartbeats 1500000 in
/-- A pointwise-fixed split torus lies in the maximal split torus of an
apartment through a point fixed by the finite chart action. -/
theorem exists_thetaFixedPoint_translatedApartment_of_splitTorus [Finite Θ]
    (hρ : IsThetaBuildingAction F θ B ρ) (i : S.toGrp ⟶ H) (hi : IsSplitSubtorus i)
    (hθ : ∀ t, i ≫ (θ t).asIso.hom = i) :
    ∃ (g : rationalPoints H) (f : S ⟶ B.S) (a : B.Apartment),
      CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom = i ∧
      ∀ t, ρ t (g • B.apartmentMap a) = g • B.apartmentMap a := by
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨M, j, hj, f₀, hf₀⟩ := exists_maximalSplitTorus_extension H i hi
  obtain ⟨g₀, e₀, he₀⟩ :=
    (maximalSplitTorusConjugacy K H B.isConnectedReductive).1 B.S M B.i j
      B.isMaximalSplitTorus hj
  let f : S ⟶ B.S := Additive.ofMul (f₀ ≫ e₀.inv)
  have hf : CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g₀).hom = i := by
    rw [he₀]
    change (f₀ ≫ e₀.inv) ≫ e₀.hom ≫ j = i
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hf₀
  let a := Classical.arbitrary B.Apartment
  let x₀ := g₀ • B.apartmentMap a
  have hunits (s : rationalPoints S.toGrp)
      (hs : s ∈ characterValuationKernel (valuation F) S.toGrp) :
      rationalPoints.map i s • x₀ = x₀ := by
    have h := B.apartment.map_torusUnits_smul_apartmentMap (valuation F) B.centralizer
      B.isOmegaCompatible f s hs a
    rw [← hf, ← Category.assoc, rationalPoints.map_comp_apply, rationalPoints_map_innerIso,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_smul, mul_smul]
    change g₀ • _ • g₀⁻¹ • g₀ • B.apartment.apartmentMap a = g₀ • B.apartment.apartmentMap a
    rw [inv_smul_smul, h]
  let Ω := Set.range fun t : Θ => ρ t x₀
  have hΩ (t : Θ) : ρ t '' Ω = Ω := by
    ext y
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨t * s, ?_⟩
      change ρ (t * s) x₀ = ρ t (ρ s x₀)
      rw [map_mul]
      rfl
    · rintro ⟨s, rfl⟩
      refine ⟨ρ (t⁻¹ * s) x₀, ⟨t⁻¹ * s, rfl⟩, ?_⟩
      change ρ t (ρ (t⁻¹ * s) x₀) = ρ s x₀
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
  obtain ⟨x, hx, hxfix⟩ := exists_thetaFixedPoint_of_finite_invariant hρ Ω
    (Set.range_nonempty _) (Set.finite_range _) hΩ
  have hxunits (s : rationalPoints S.toGrp)
      (hs : s ∈ characterValuationKernel (valuation F) S.toGrp) :
      rationalPoints.map i s • x = x := by
    have h (t : Θ) : rationalPoints.map i s • ρ t x₀ = ρ t x₀ := by
      have he := hρ.map_smul t (rationalPoints.map i s) x₀
      rw [hunits s hs, ← rationalPoints.map_comp_apply, hθ t] at he
      exact he.symm
    apply hxfix (rationalPoints.map i s)
    ext y
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, (h t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨ρ t x₀, ⟨t, rfl⟩, h t⟩
  obtain ⟨g, f, z, hf, hz⟩ :=
    exists_translatedApartment_of_unitFixed_splitTorus B i hi x hxunits
  exact ⟨g, f, z, hf, fun t => by rw [hz]; exact hx t⟩

end MaximalUnramified
end Langlands.Geometry.Building
