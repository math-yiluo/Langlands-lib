import Langlands.Geometry.Building.DepthZero.GeneralLinear.Rotation
import Langlands.Geometry.Building.FullValidity.DatumTransport.AffineApartment
import Langlands.Geometry.Building.AffineFacetTransport
import Langlands.Geometry.Building.ValuationBuildingRealizationTransport
import Langlands.Geometry.Building.BuildingFacetIncidence
import Langlands.Geometry.Building.AffineChamberTransitivity
import Langlands.Geometry.Building.IwahoriWeylExactSequenceReduction
import Langlands.Geometry.Building.SimplyConnectedNormalizerAffineWeylProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.Geometry.Building.IwahoriWeylChamberFromExactSequence
import Langlands.Geometry.Building.IwahoriWeylChamberLemmas

/-!
# Rotations of the chambers of the apartment of `GL_N`

For building data `B` of `G = GL_N` over a nonarchimedean local field `F`, a rotation of a
chamber `C` (`IsChamberRotation`) is a point `τ` of the normalizer `N(F)` of the maximal split
torus that stabilizes `C`, has `ord(det τ) = 1`, moves a vertex `x₀` of `C` through all vertices
of `C` with period exactly `N`, and moves a point `y ∈ C` when `N ≥ 2`.

The standard chamber of the diagonal apartment has such a rotation (module
`Langlands.Geometry.Building.DepthZero.GeneralLinear.Rotation`). This module moves it to the
apartment of arbitrary data by conjugating the maximal split torus to the diagonal one
(`exists_isChamberRotation`), and then to an arbitrary chamber by the simple transitivity of the
affine Weyl group on chambers (`exists_isChamberRotation_of_isChamber`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.GeneralLinearParahoric

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}

/-- A rotation of the chamber `C` of the apartment of building data `B` of `GL_N` around the
vertex `x₀`: `τ ∈ N(F)` stabilizes `C`, has `ord(det τ) = 1`, its powers move `x₀` through
exactly the vertices of `C` with period `N`, and it moves the point `y ∈ C` when `N ≥ 2`. -/
structure IsChamberRotation
    (B : ValuationBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (C : Set B.Apartment) (τ : normalizerPoints B.i) (x₀ y : B.Apartment) : Prop where
  isChamber : AffineRootSystem.IsChamber B.affineRoots C
  smul_eq : τ • C = C
  det_eq : Plancherel.fieldOrderUnits F (Matrix.GeneralLinearGroup.det
    (toMatrixGL (τ : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))))) =
      Multiplicative.ofAdd 1
  zpow_smul_eq_iff : ∀ a b : ℤ, τ ^ a • x₀ = τ ^ b • x₀ ↔ (N : ℤ) ∣ a - b
  setOf_isFaceOf :
    {x | AffineRootSystem.IsFaceOf B.affineRoots {x} C} = Set.range fun a : ℤ => τ ^ a • x₀
  mem : y ∈ C
  smul_ne : 2 ≤ N → τ • y ≠ y

/-- The rotation of the standard chamber of the apartment of transported data whose torus is
the diagonal torus. -/
theorem isChamberRotation_basedTransport_std
    (B : ValuationBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (σ : B.S ≅ diagonalSplitTorus F N)
    (f : GeneralLinear.groupScheme (Fin N) (CommRingCat.of F) ≅
      GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))
    (h : B.i ≫ f.hom = CommGroupScheme.groupHom σ.hom ≫ diagTorus F N) (hN : 0 < N) :
    IsChamberRotation (B.basedTransport σ f h) (stdChamber (B.basedTransport σ f h).apartment)
      (rotation F N) (vertex (B.basedTransport σ f h).apartment 0)
      (stdPoint (B.basedTransport σ f h).apartment) where
  isChamber := isChamber_stdChamber _
  smul_eq := rotation_smul_stdChamber _
  det_eq := fieldOrderUnits_det_rotation hN
  zpow_smul_eq_iff := rotation_zpow_smul_vertex_zero_eq_iff _ hN
  setOf_isFaceOf := setOf_isFaceOf_stdChamber _ hN
  mem := stdPoint_mem_stdChamber _
  smul_ne := rotation_smul_stdPoint_ne _

/-- A rotation of a chamber of transported data pulls back to a rotation of the corresponding
chamber of the original data, when the comparison of normalizers preserves determinants. -/
theorem IsChamberRotation.of_basedTransport
    (B : ValuationBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : S.toGrp ⟶ GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)} (σ : B.S ≅ S)
    (f : GeneralLinear.groupScheme (Fin N) (CommRingCat.of F) ≅
      GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))
    (h : B.i ≫ f.hom = CommGroupScheme.groupHom σ.hom ≫ j)
    {C : Set (B.basedTransport σ f h).Apartment} {τ : normalizerPoints (B.basedTransport σ f h).i}
    {x₀ y : (B.basedTransport σ f h).Apartment}
    (hR : IsChamberRotation (B.basedTransport σ f h) C τ x₀ y)
    (hdet : Matrix.GeneralLinearGroup.det (toMatrixGL
        ((normalizerPointsTransportEquiv σ f h).symm τ :
          rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))) =
      Matrix.GeneralLinearGroup.det (toMatrixGL
        (τ : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))))) :
    IsChamberRotation B ((B.basedApartmentEquiv σ f h).symm '' C)
      ((normalizerPointsTransportEquiv σ f h).symm τ) ((B.basedApartmentEquiv σ f h).symm x₀)
      ((B.basedApartmentEquiv σ f h).symm y) := by
  set E := B.basedApartmentEquiv σ f h with hEdef
  set T : normalizerPoints B.i ≃* normalizerPoints (B.basedTransport σ f h).i :=
    normalizerPointsTransportEquiv σ f h with hTdef
  have hE : ∀ (n : normalizerPoints B.i) (x : B.Apartment), E (n • x) = T n • E x :=
    fun n x => B.normalizerAction_basedTransport σ f h n x
  have hsymm : ∀ (n : normalizerPoints (B.basedTransport σ f h).i) (x : (B.basedTransport σ f h).Apartment),
      T.symm n • E.symm x = E.symm (n • x) := by
    intro n x
    apply E.injective
    rw [hE, T.apply_symm_apply, E.apply_symm_apply, E.apply_symm_apply]
  have hzpow : ∀ (a : ℤ) (x : (B.basedTransport σ f h).Apartment),
      T.symm τ ^ a • E.symm x = E.symm (τ ^ a • x) := by
    intro a x
    rw [← map_zpow, hsymm]
  have hEC : E '' (E.symm '' C) = C := by
    rw [Set.image_image]
    simp only [AffineEquiv.apply_symm_apply, Set.image_id']
  have hroots := B.transportedRoots_basedApartmentEquiv σ f h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (AffineRootSystem.isChamber_image_transportedRoots_iff E B.affineRoots _).1
    rw [hroots, hEC]
    exact hR.isChamber
  · calc T.symm τ • (E.symm '' C) = E.symm '' (τ • C) := by
          rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
          exact Set.image_congr fun x _ => hsymm τ x
      _ = E.symm '' C := by rw [hR.smul_eq]
  · rw [hdet]
    exact hR.det_eq
  · intro a b
    change T.symm τ ^ a • E.symm x₀ = T.symm τ ^ b • E.symm x₀ ↔ _
    rw [hzpow, hzpow, E.symm.injective.eq_iff]
    exact hR.zpow_smul_eq_iff a b
  · ext x
    rw [Set.mem_ofPred_eq, ← AffineRootSystem.isFaceOf_image_transportedRoots_iff E, hroots,
      hEC, Set.image_singleton]
    change E x ∈ {x | AffineRootSystem.IsFaceOf _ {x} C} ↔ _
    rw [hR.setOf_isFaceOf, Set.mem_range, Set.mem_range]
    refine exists_congr fun a => ?_
    change _ ↔ T.symm τ ^ a • E.symm x₀ = x
    rw [hzpow]
    constructor
    · intro hx
      rw [hx, E.symm_apply_apply]
    · intro hx
      rw [← hx, E.apply_symm_apply]
  · exact Set.mem_image_of_mem _ hR.mem
  · intro hN hfix
    apply hR.smul_ne hN
    apply E.symm.injective
    rw [← hsymm]
    exact hfix

/-- Every building data of `GL_N` has a rotation of some chamber of its apartment. -/
theorem exists_isChamberRotation
    (B : ValuationBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hN : 0 < N) : ∃ C τ x₀ y, IsChamberRotation B C τ x₀ y := by
  obtain ⟨g₀, e, he⟩ := (maximalSplitTorusConjugacy F _ B.isConnectedReductive).1
    B.S (diagonalSplitTorus F N) B.i (diagTorus F N) B.isMaximalSplitTorus
    (GeneralLinear.isMaximalSplitTorus_diagonalTorus F)
  let σ : B.S ≅ diagonalSplitTorus F N :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  have hσ : B.i ≫ ((GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).innerIso g₀).hom =
      CommGroupScheme.groupHom σ.hom ≫ diagTorus F N := he
  have hφ : rationalPoints.map
      ((GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).innerIso g₀).hom =
      (MulAut.conj g₀).toMonoidHom :=
    MonoidHom.ext fun x => by
      rw [rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self]
      rfl
  refine ⟨_, _, _, _, (isChamberRotation_basedTransport_std B σ _ hσ hN).of_basedTransport
    B σ _ hσ ?_⟩
  set T := normalizerPointsTransportEquiv σ _ hσ
  have h1 : ((T (T.symm (rotation F N)) : normalizerPoints (diagTorus F N)) :
      rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) =
      g₀ * (T.symm (rotation F N) : rationalPoints _) * g₀⁻¹ := by
    have := congrArg (fun φ => φ ((T.symm (rotation F N) : normalizerPoints B.i) :
      rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))) hφ
    exact this
  rw [T.apply_symm_apply] at h1
  rw [h1, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- Conjugating a rotation by a normalizer point gives a rotation of the translated chamber. -/
theorem IsChamberRotation.smul
    {B : ValuationBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))}
    {C : Set B.Apartment} {τ : normalizerPoints B.i} {x₀ y : B.Apartment}
    (hR : IsChamberRotation B C τ x₀ y) (m : normalizerPoints B.i) :
    IsChamberRotation B (m • C) (m * τ * m⁻¹) (m • x₀) (m • y) := by
  have himg : ∀ (n : normalizerPoints B.i) (S : Set B.Apartment),
      B.apartment.normalizerAffineEquiv n '' S = n • S := fun _ _ => rfl
  have hconj : ∀ (a : ℤ) (x : B.Apartment), (m * τ * m⁻¹) ^ a • (m • x) = m • (τ ^ a • x) := by
    intro a x
    rw [conj_zpow, mul_smul, mul_smul, inv_smul_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← himg]
    exact hR.isChamber.image (B.apartment.normalizerAffineEquiv_mem_rootStabilizer m)
  · rw [mul_smul, mul_smul, inv_smul_smul, hR.smul_eq]
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    rw [mul_inv_cancel_comm]
    simpa only [map_mul] using hR.det_eq
  · intro a b
    rw [hconj, hconj, smul_left_cancel_iff]
    exact hR.zpow_smul_eq_iff a b
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hx
      have h1 := hx.image (B.apartment.normalizerAffineEquiv_mem_rootStabilizer m⁻¹)
      rw [Set.image_singleton, himg, inv_smul_smul,
        KPApartmentData.normalizerAffineEquiv_apply] at h1
      have h2 : m⁻¹ • x ∈ {x | AffineRootSystem.IsFaceOf B.affineRoots {x} C} := h1
      rw [hR.setOf_isFaceOf] at h2
      obtain ⟨a, ha⟩ := h2
      refine ⟨a, ?_⟩
      rw [hconj, show τ ^ a • x₀ = m⁻¹ • x from ha, smul_inv_smul]
    · rintro ⟨a, rfl⟩
      have h2 : τ ^ a • x₀ ∈ {x | AffineRootSystem.IsFaceOf B.affineRoots {x} C} := by
        rw [hR.setOf_isFaceOf]
        exact ⟨a, rfl⟩
      have h1 := (show AffineRootSystem.IsFaceOf B.affineRoots {τ ^ a • x₀} C from h2).image
        (B.apartment.normalizerAffineEquiv_mem_rootStabilizer m)
      rw [Set.image_singleton, himg] at h1
      rw [hconj]
      exact h1
  · exact Set.smul_mem_smul_set hR.mem
  · intro hN hfix
    apply hR.smul_ne hN
    rwa [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff] at hfix

/-- Every chamber of the apartment of parahoric building data of `GL_N` satisfying the
apartment axioms has a rotation. -/
theorem exists_isChamberRotation_of_isChamber
    (P : ParahoricBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hP : P.apartment.SatisfiesApartmentAxioms P.centralizer) (hN : 0 < N)
    {C : Set P.Apartment} (hC : AffineRootSystem.IsChamber P.affineRoots C) :
    ∃ τ x₀ y, IsChamberRotation P.toValuationBuildingData C τ x₀ y := by
  obtain ⟨C₁, τ, x₀, y, hR⟩ := exists_isChamberRotation P.toValuationBuildingData hN
  obtain ⟨w, hw, -⟩ := P.existsUnique_affineWeyl_chamber_transport hP C₁ C hR.isChamber hC
  obtain ⟨m, hm⟩ := P.exists_normalizerZeroComponent_normalizerAffineEquiv_eq hP
    simplyConnectedNormalizerAffineWeyl w
  have hmC : (m : normalizerPoints P.i) • C₁ = C := by
    rw [← P.normalizerAffineEquiv_image, hm]
    exact hw
  rw [← hmC]
  exact ⟨_, _, _, hR.smul m⟩

end Langlands.Geometry.Building.GeneralLinearParahoric
