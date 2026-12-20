import Langlands.Endoscopy.Weighted.CellFace

/-! # The parabolic face data of a Levi cell row -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
namespace RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open MulAction ActionOrbital
open Langlands.AlgebraicGeometry.PointTopology GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
attribute [local instance] LeviDescentActual.unipotentScheme_isAffineHom

universe u i j k

set_option maxHeartbeats 800000 in
open LeviDescentActual in
/-- The parabolic face data of a cell row at one index (Waldspurger 2009, §4.4,
pp. 146–147): the differential and the rational map of the Levi inclusion, the rational
points of the unipotent radical, the integral points of the model and the unipotent Lie
algebra, with the vertices `A.Z` extended from the Levi row. -/
theorem cellFace : CellFaceStatement.{u,i,j,k} := by
  intro F _ _ _ _ _ G _ _ _ M χ _ _ _ B c m ν A
  have hG := A.group
  have hspecial := A.special
  have hUbar : IsAffineHom (Dynamic.Affine.unipotentScheme
      (M.genericCocharacter (Dynamic.oppositeCocharacter χ))).X.hom :=
    unipotentScheme_isAffineHom _
  have hZ : IsAffineHom (Dynamic.Affine.centralizerScheme
      (M.genericCocharacter χ)).X.hom := ‹IsAffineHom (M.cellLevi χ).X.hom›
  have hD : lieDiscriminant F (Lie.targetMapLieHom (M.cellLeviHom χ) F (B.point c)) ≠ 0 :=
    A.regular
  have hcent : ∀ y : Space G, ⁅Lie.targetMapLieHom (M.cellLeviHom χ) F (B.point c), y⁆ = 0 →
      y ∈ LinearMap.range (Lie.targetMapLieHom (M.cellLeviHom χ) F :
        Space (M.cellLevi χ) →ₗ[F] Space G) := A.centralizer
  -- the equivariance of the differential
  have he : ∀ (l : rationalPoints (M.cellLevi χ)) (y : Space (M.cellLevi χ)),
      rationalPoints.map (M.cellLeviHom χ) l • Lie.targetMapLieHom (M.cellLeviHom χ) F y =
        Lie.targetMapLieHom (M.cellLeviHom χ) F (l • y) :=
    smul_targetMapLieHom _
  -- the Haar measures on the unipotent radical and its Lie algebra, and the lattice
  obtain ⟨_, hlatO, ⟨du, hduH, hdu⟩, ⟨dn, hdnH, hdn⟩⟩ := unipotentHaar hG M hspecial χ
  have hKmeas : MeasurableSet (M.integralPoints : Set (rationalPoints G)) :=
    M.isOpen_integralPoints_localField.measurableSet
  have hdk : IsProbabilityMeasure
      (A.dg.comap (Subtype.val : M.integralPoints → rationalPoints G)) := by
    have hemb : MeasurableEmbedding (Subtype.val : M.integralPoints → rationalPoints G) :=
      MeasurableEmbedding.subtype_coe hKmeas
    constructor
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe]
    exact A.mass
  -- the decomposition `𝔤 = 𝔩 ⊕ 𝔲 ⊕ 𝔲̄` and the splitting of the lattice
  obtain ⟨hinj, hcompl, hdisj, hdec⟩ := leviLatticeActual hG M hspecial χ
  have hsplit : ∀ (z : Space (M.cellLevi χ)) (N : Space G), N ∈ unipotentLie M χ →
      (Lie.targetMapLieHom (M.cellLeviHom χ) F z + N ∈ lattice M ↔
        Lie.targetMapLieHom (M.cellLeviHom χ) F z ∈ lattice M ∧ N ∈ lattice M) := by
    intro z N hN
    let latA : AddSubgroup (Space G) :=
      { carrier := lattice M
        add_mem' := fun {a b} ha hb => by
          simp only [lattice, Set.mem_ofPred_eq, map_add] at ha hb ⊢
          exact add_mem ha hb
        zero_mem' := by
          simp only [lattice, Set.mem_ofPred_eq, map_zero]
          exact zero_mem _
        neg_mem' := fun {a} ha => by
          simp only [lattice, Set.mem_ofPred_eq, map_neg] at ha ⊢
          exact neg_mem ha }
    exact leviLattice.{u, u, u} (Lie.targetMapLieHom (M.cellLeviHom χ) F).toLinearMap
      (unipotentLie M χ) _ latA hcompl.disjoint hdisj hdec z N hN
  -- the change of variables on the unipotent radical at each Levi conjugate of the point
  have hC : ∀ (l : rationalPoints (M.cellLevi χ)) (φ : Space G → ℝ≥0∞), Measurable φ →
      ∫⁻ t, φ ((t : rationalPoints G)⁻¹ •
          Lie.targetMapLieHom (M.cellLeviHom χ) F (l⁻¹ • B.point c) -
          Lie.targetMapLieHom (M.cellLeviHom χ) F (l⁻¹ • B.point c)) ∂du =
        ENNReal.ofReal (lieDiscriminantFactor F (B.point c) /
          lieDiscriminantFactor F (Lie.targetMapLieHom (M.cellLeviHom χ) F (B.point c))) *
          ∫⁻ N, φ N ∂dn := by
    intro l φ hφ
    have hμ := M.genericCocharacter_opposite χ
    obtain ⟨hu, hubar⟩ := leviBracket hG (M.genericCocharacter χ)
      (M.genericCocharacter (Dynamic.oppositeCocharacter χ)) hμ (l⁻¹ • B.point c)
    obtain ⟨hpair, hpair'⟩ := leviKillingPairing hG (M.genericCocharacter χ)
      (M.genericCocharacter (Dynamic.oppositeCocharacter χ)) hμ
    have hu' : ∀ N ∈ unipotentLie M χ, LieAlgebra.ad F (Space G)
        (Lie.targetMapLieHom (M.cellLeviHom χ) F (l⁻¹ • B.point c)) N ∈
          unipotentLie M χ := hu
    have hez : Lie.targetMapLieHom (M.cellLeviHom χ) F (l⁻¹ • B.point c) =
        rationalPoints.map (M.cellLeviHom χ) l⁻¹ •
          Lie.targetMapLieHom (M.cellLeviHom χ) F (B.point c) := (he _ _).symm
    have hker : ∀ y : Space G,
        ⁅Lie.targetMapLieHom (M.cellLeviHom χ) F (l⁻¹ • B.point c), y⁆ = 0 →
        y ∈ LinearMap.range (Lie.targetMapLieHom (M.cellLeviHom χ) F :
          Space (M.cellLevi χ) →ₗ[F] Space G) := by
      intro y hy
      rw [hez, map_inv] at hy
      have h1 : ⁅Lie.targetMapLieHom (M.cellLeviHom χ) F (B.point c),
          rationalPoints.map (M.cellLeviHom χ) l • y⁆ = 0 := by
        have h2 := congrArg (fun v => rationalPoints.map (M.cellLeviHom χ) l • v) hy
        simp only [smul_lie_rational, smul_zero_rational, smul_inv_smul] at h2
        exact h2
      obtain ⟨w, hw⟩ := hcent _ h1
      refine ⟨l⁻¹ • w, ?_⟩
      change Lie.targetMapLieHom (M.cellLeviHom χ) F (l⁻¹ • w) = y
      change Lie.targetMapLieHom (M.cellLeviHom χ) F w = _ at hw
      rw [← he, hw, map_inv, inv_smul_smul]
    have hLD := leviDiscriminant.{u, u, u}.2
      (Lie.targetMapLieHom (M.cellLeviHom χ) F) (unipotentLie M χ) _ hinj hcompl
      hdisj (l⁻¹ • B.point c) (killingForm F (Space G)) hker
      (fun a b => LieModule.traceForm_apply_lie_apply' F _ _ _ a b) hpair hpair' hu' hubar
    have hDz : lieDiscriminant F
        (Lie.targetMapLieHom (M.cellLeviHom χ) F (l⁻¹ • B.point c)) ≠ 0 := by
      rw [hez, lieDiscriminant_smul_rational]
      exact hD
    have hdet : LinearMap.det ((LieAlgebra.ad F (Space G)
        (Lie.targetMapLieHom (M.cellLeviHom χ) F (l⁻¹ • B.point c))).restrict hu') ≠ 0 := by
      intro h0
      apply hDz
      rw [hLD.1, h0]
      ring
    have hDx : lieDiscriminant F (l⁻¹ • B.point c) ≠ 0 := by
      intro h0
      apply hDz
      rw [hLD.1, h0]
      ring
    have hfpos : 0 < lieDiscriminantFactor F (l⁻¹ • B.point c) :=
      Real.sqrt_pos.mpr (AbsoluteValue.pos _ hDx)
    have hfx : lieDiscriminantFactor F (B.point c) =
        lieDiscriminantFactor F (l⁻¹ • B.point c) := by
      unfold lieDiscriminantFactor
      rw [lieDiscriminant_smul_rational]
    have hfex : lieDiscriminantFactor F (Lie.targetMapLieHom (M.cellLeviHom χ) F (B.point c)) =
        lieDiscriminantFactor F
          (Lie.targetMapLieHom (M.cellLeviHom χ) F (l⁻¹ • B.point c)) := by
      unfold lieDiscriminantFactor
      rw [hez, lieDiscriminant_smul_rational]
    have hratio := (congr_arg₂ (fun a b => ENNReal.ofReal (a / b)) hfx hfex).trans
      (ofReal_inv_eq_ratio hfpos.ne' hLD.2).symm
    exact (@UnipotentPushforward.unipotentPushforward F _ _ _ _ G _ _ hG M hspecial χ _ _
      du _ hdu dn hdnH hdn (l⁻¹ • B.point c) hu' hdet φ hφ).trans
      (congrArg (· * ∫⁻ N, φ N ∂dn) hratio.symm)
  -- measurability of the weights and of the two orbit tests
  obtain ⟨hw, hwL, ht, htL⟩ := B.measurable c A.group A.special A.stabilizer_eq
  refine ⟨{ e := Lie.targetMapLieHom (M.cellLeviHom χ) F
            point := rfl
            lattice := rfl
            f := rationalPoints.map (M.cellLeviHom χ)
            equivariant := he
            regular := A.regular
            U := IntegralModel.subgroupFunctorPoints
              (Dynamic.unipotent (M.genericCocharacter χ))
            K := M.integralPoints
            du := du
            dk := A.dg.comap Subtype.val
            prob := hdk
            iwasawa := ?_
            n := unipotentLie M χ
            dn := dn
            measurable := hlatO.measurableSet
            invariant := fun a ha y => smul_mem_lattice M ha y
            split := hsplit
            volume := hdn
            change := hC
            weight := fun l t a => congrArg (arthurWeight B.dv)
              (B.vertices_factor c A.group A.special A.stabilizer_eq l t a)
            weight_meas := hw
            levi_meas := hwL
            test_meas := ht
            levi_test := htL }, rfl, rfl, rfl, rfl, rfl⟩
  intro Φ hΦ
  rw [@LeviIwasawaProof.leviIwasawa F _ _ _ _ G _ _ hG M hspecial χ _ _ A.dg A.haar B.dl B.haar
    du hduH A.mass B.mass hdu _ _ A.stabilizer_eq.le A.closed A.stabilizer_eq.ge
    A.dh A.subgroup A.right (m.dt c) (m.haar c) (m.right c) A.push
    (TwistedSpace.quotientMeasurableSpace (B.T c)) (TwistedSpace.quotientBorelSpace (B.T c))
    (B.row.quot c) (B.row.borelQ c) ν (m.ν c) A.compatible (m.compatible c) Φ hΦ]
  refine lintegral_congr fun p => lintegral_congr fun t => lintegral_congr fun a => ?_
  exact congrArg Φ (leviCoset_out _ _ _ _ _ p).symm

end RationalLie
end Langlands.Endoscopy.Weighted
