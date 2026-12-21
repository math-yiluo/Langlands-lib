import Langlands.Endoscopy.Weighted.CellFace
import Langlands.Endoscopy.Weighted.ParahoricRadicalProof
import Langlands.Endoscopy.Weighted.RationalLieStabilizer

/-! # Descent of weighted integrals at toral elements of a hyperspecial Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open MulAction ActionOrbital GroupScheme LeviDescentActual LeviLatticeActual
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u i j k l

/-- A scalar weight given by the Levi factor is locally constant on both quotients. -/
theorem LeviDecomposition.locallyConstant_weights {G L : Type*} [Group G] [Group L]
    [TopologicalSpace G] [TopologicalSpace L] [IsTopologicalGroup G] [IsTopologicalGroup L]
    {f : L →* G} {U K T : Subgroup G} {S : Subgroup L} (A : LeviDecomposition f U K)
    (hK : IsOpen (K : Set G)) (hL : IsOpen (K.comap f : Set L))
    (w : LeftQuotient T → ℝ) (v : LeftQuotient S → ℝ)
    (hw : ∀ (m : L) (t : U) (c : K), w (Quotient.mk _ (f m * ((t : G) * c))) =
        v (Quotient.mk _ m)) : IsLocallyConstant w ∧ IsLocallyConstant v := by
  constructor
  · apply locallyConstant_of_open_right w hK
    intro g k hk
    obtain ⟨m, t, ht, c, hc, rfl⟩ := A.factor g
    rw [mul_assoc _ c k, mul_assoc (f m), mul_assoc (f m)]
    exact (hw m ⟨t, ht⟩ ⟨c * k, K.mul_mem hc hk⟩).trans (hw m ⟨t, ht⟩ ⟨c, hc⟩).symm
  · apply locallyConstant_of_open_right v hL
    intro m k hk
    rw [← hw (m * k) 1 1, ← hw m 1 ⟨f k, hk⟩]
    simp

namespace RationalLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd unipotentScheme_isAffineHom

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (M : IntegralModel ↥𝒪[F] F G)
  (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
  [IsAffine (M.cellLevi χ).X.left] [IsAffineHom (M.cellLevi χ).X.hom]
  [LocallyOfFiniteType (M.cellLevi χ).X.hom]

/-- Hyperspecial reduction and a maximal torus representing the full ambient
centralizer of the image of the Levi vector. -/
structure ToralCell (x : Space (M.cellLevi χ)) : Prop where
  group : IsConnectedReductive G
  special : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group)
  toral : ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
    IsMaximalTorus j ∧ (Lie.elementCentralizer G (leviLie M χ x).toMul).IsRepresentedBy j

namespace ToralCell

variable {M χ} {x : Space (M.cellLevi χ)} (A : ToralCell M χ x)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffine (M.cellLevi χ).X.left] [LocallyOfFiniteType (M.cellLevi χ).X.hom] in
private theorem weight_zero (x : Space (M.cellLevi χ)) :
    leviLie M χ x ∈ weightSpace (M.genericCocharacter χ) 0 := by
  have he : LinearMap.range (leviLie M χ).toLinearMap = weightSpace (M.genericCocharacter χ) 0 := by
    rw [leviLie, range_cellLeviHom, Gm.powerHom_apply, zero_smul]
  rw [← he]
  exact LinearMap.mem_range_self _ _

include A

omit [IsAffine (M.cellLevi χ).X.left] [LocallyOfFiniteType (M.cellLevi χ).X.hom] in
/-- The discriminant is nonzero by the opposite root spaces of the representing torus. -/
theorem regular : lieDiscriminant F (leviLie M χ x) ≠ 0 := by
  have : Smooth G.X.hom := A.group.smooth
  have : IsAffineHom (Dynamic.Affine.centralizerScheme (M.genericCocharacter χ)).X.hom :=
    ‹IsAffineHom (M.cellLevi χ).X.hom›
  obtain ⟨T, j, hj, hr⟩ := A.toral
  have hb := leviBracket A.group _ _ (M.genericCocharacter_opposite χ) x
  rw [range_unipotentHom, range_unipotentHom_opposite] at hb
  exact (RadicalOpposition.centralizer_det _ j A.group hj _ (weight_zero x) hr hb.1 hb.2).2.1

omit [IsAffine (M.cellLevi χ).X.left] [LocallyOfFiniteType (M.cellLevi χ).X.hom] in
/-- The cocharacter factors through the commutative centralizer, which therefore
lies in the Levi. Injectivity of the differential identifies both stabilizers. -/
theorem stabilizer_eq :
    (stabilizer (rationalPoints (M.cellLevi χ)) x).map (rationalPoints.map (M.cellLeviHom χ)) =
      stabilizer (rationalPoints G) (leviLie M χ x) := by
  refine le_antisymm (stabilizer_map_le _ _ (smul_targetMapLieHom _) _) ?_
  obtain ⟨T, j, _, hr⟩ := A.toral
  have hν := (Lie.range_le_elementCentralizer_iff_weightSpace_zero
    (M.genericCocharacter χ) (leviLie M χ x).toMul).mpr (weight_zero x)
  have hsub := range_le_torusCentralizer_of_factor _ j _ (hr.factorHom_comp _ hν)
  rw [hr.2, torusCentralizer_gm_eq_dynamicCentralizer,
    ← (M.isRepresentedBy_cellLeviHom χ).2] at hsub
  have hle : stabilizer (rationalPoints G) (leviLie M χ x) ≤
      (rationalPoints.map (M.cellLeviHom χ)).range := by
    rw [stabilizer_eq_elementCentralizer]
    exact hsub _
  intro g hg
  obtain ⟨m, rfl⟩ := hle hg
  refine ⟨m, mem_stabilizer_iff.mpr ?_, rfl⟩
  have : Mono (M.cellLeviHom χ).hom.hom := (M.isRepresentedBy_cellLeviHom χ).1
  apply Lie.targetMapLinear_injective (M.cellLeviHom χ) F
  rw [mem_stabilizer_iff, leviLie, smul_targetMapLieHom] at hg
  exact hg

omit [IsAffine (M.cellLevi χ).X.left] [LocallyOfFiniteType (M.cellLevi χ).X.hom]
    [LocallyOfFiniteType G.X.hom] in
theorem split (z : Space (M.cellLevi χ)) (N : Space G) (hN : N ∈ unipotentLie M χ) :
    leviLie M χ z + N ∈ lattice M ↔ leviLie M χ z ∈ lattice M ∧ N ∈ lattice M := by
  obtain ⟨_, hc, hd, he⟩ := leviLatticeActual A.group M A.special χ
  let Λ : AddSubgroup (Space G) := M.lieLattice.toAddSubgroup.comap
    (GenericLie.equiv ↥𝒪[F] G).symm.toLinearMap.toAddMonoidHom
  exact leviLattice (leviLie M χ).toLinearMap (unipotentLie M χ) _ Λ hc.disjoint hd he z N hN

local notation "L₀" => M.cellLevi χ
local notation "ι₀" => rationalPoints.map (M.cellLeviHom χ)
local notation "H₀" => stabilizer (rationalPoints G) (leviLie M χ x)
local notation "S₀" => stabilizer (rationalPoints (L₀)) x

/-- Normalized descent for any two Arthur weights that agree on Iwasawa factors.
The Levi unit is the inverse image of the ambient lattice by the differential. -/
theorem integral
    (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
    (dl : Measure (rationalPoints (L₀))) [dl.IsHaarMeasure]
    (hdg : dg (M.integralPoints : Set (rationalPoints G)) = 1)
    (hdl : dl ((ι₀) ⁻¹' M.integralPoints) = 1)
    (dh : Measure (H₀)) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
    (dhL : Measure (S₀)) [dhL.IsHaarMeasure] [dhL.IsMulRightInvariant]
    (hdh : dh = dhL.map (fun h => ⟨(ι₀) h, A.stabilizer_eq.le ⟨h, h.2, rfl⟩⟩))
    [MeasurableSpace (LeftQuotient (H₀))] [BorelSpace (LeftQuotient (H₀))]
    [MeasurableSpace (LeftQuotient (S₀))] [BorelSpace (LeftQuotient (S₀))]
    (ν : Measure (LeftQuotient (H₀))) (νL : Measure (LeftQuotient (S₀)))
    (hν : IsCompatible _ dg dh ν) (hνL : IsCompatible _ dl dhL νL)
    {I : Type i} [Finite I] {V : Type j} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (dv : Measure V) [dv.IsAddHaarMeasure]
    {IL : Type k} [Finite IL] {VL : Type l} [NormedAddCommGroup VL] [NormedSpace ℝ VL]
    [FiniteDimensional ℝ VL] [MeasurableSpace VL] [BorelSpace VL]
    (dvL : Measure VL) [dvL.IsAddHaarMeasure]
    (Y : LeftQuotient (H₀) → I → V) (YL : LeftQuotient (S₀) → IL → VL)
    (hY : ∀ (m : rationalPoints (L₀))
      (t : IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)))
      (c : M.integralPoints),
      arthurWeight dv (Y (Quotient.mk _ ((ι₀) m * ((t : rationalPoints G) * c)))) =
        arthurWeight dvL (YL (Quotient.mk _ m))) :
    weightedLieIntegral F (rationalPoints G) (leviLie M χ x) ν dv Y (unitTest (lattice M)) =
      weightedLieIntegral F (rationalPoints (L₀)) x νL dvL YL
        (unitTest (leviLie M χ ⁻¹' lattice M)) := by
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField A.group A.special
  have hK := M.isOpen_integralPoints_localField
  have hL := CellRow.open_level (M := M) (χ := χ)
  obtain ⟨hw, hwL⟩ := (cellDecomposition M χ A.group A.special).locallyConstant_weights
    hK hL (fun q => arthurWeight dv (Y q)) (fun q => arthurWeight dvL (YL q)) hY
  obtain ⟨_, hlat, ⟨du, _, hdu⟩, ⟨dn, _, hdn⟩⟩ := unipotentHaar A.group M A.special χ
  have : IsProbabilityMeasure (dg.comap (Subtype.val : M.integralPoints → rationalPoints G)) := by
    have i : MeasurableEmbedding (Subtype.val : M.integralPoints → rationalPoints G) :=
      MeasurableEmbedding.subtype_coe hK.measurableSet
    constructor
    rw [i.comap_apply, Set.image_univ, Subtype.range_coe]
    exact hdg
  refine leviDescent.{u,u,u,u,u,i,j,k,l} (leviLie M χ) (ι₀) (smul_targetMapLieHom _) x
    A.regular ν νL (IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)))
    M.integralPoints du (dg.comap Subtype.val) ?_ (unipotentLie M χ) dn (lattice M)
    hlat.measurableSet (fun _ hc => smul_mem_lattice M hc) A.split hdn
    (fun m => (parahoricRadical A.group M χ x A.toral du hdu dn hdn m).2.2)
    dv dvL Y YL hY hw.continuous.measurable hwL.continuous.measurable
    (measurable_unit_orbit _ _ hK (fun _ => smul_mem_lattice M))
    (measurable_unit_orbit _ _ hL ?_)
  · intro Φ hΦ
    rw [LeviIwasawaProof.leviIwasawa A.group M A.special χ dg dl du hdg hdl hdu _ _
      A.stabilizer_eq.le (stabilizerStatement G _).1 A.stabilizer_eq.ge dh dhL hdh ν νL hν hνL Φ hΦ]
    simp_rw [leviCoset_out]
  · intro m hm y
    rw [Set.mem_preimage, Set.mem_preimage, leviLie, ← smul_targetMapLieHom]
    exact smul_mem_lattice M (g := (ι₀) m) hm _

end ToralCell

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {M χ}

/-- The cell row comparison at a toral point, in arbitrary characteristic. -/
theorem CellRow.Comparison.term_toral {B : CellRow.{u,i,j,k} M χ} {c : B.C}
    {m : B.row.Measures} {ν : Measure (LeftQuotient (B.T c))} (A : B.Comparison c m ν)
    (ht : ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧ (Lie.elementCentralizer G (B.image c).toMul).IsRepresentedBy j) :
    weightedLieIntegral F (rationalPoints G) (B.image c) ν B.dv A.Z (unitTest (lattice M)) =
      B.row.term m c := by
  have hc : ToralCell M χ (B.point c) := ⟨A.group, A.special, ht⟩
  exact @ToralCell.integral.{u,i,j,i,j} F _ _ _ _ G _ _ _ M χ _ _ _ (B.point c) hc
    A.dg A.haar B.dl B.haar A.mass B.mass A.dh A.subgroup A.right (m.dt c) (m.haar c) (m.right c)
    A.push (TwistedSpace.quotientMeasurableSpace (B.T c)) (TwistedSpace.quotientBorelSpace (B.T c))
    (B.row.quot c) (B.row.borelQ c) ν (m.ν c) A.compatible (m.compatible c)
    B.I _ B.V _ _ _ _ _ B.dv B.haarV B.I _ B.V _ _ _ _ _ B.dv B.haarV
    A.Z (B.Y c) (fun l t a => congrArg (arthurWeight B.dv)
      (B.vertices_factor c A.group A.special A.stabilizer_eq l t a))

end RationalLie
end Langlands.Endoscopy.Weighted
