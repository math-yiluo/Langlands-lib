import Langlands.Endoscopy.Weighted.ToralCellDescent

/-! # The integral radical at a unit discriminant ratio -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open MulAction ActionOrbital GroupScheme LeviDescentActual LeviLatticeActual
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 12000

/-- A right-invariant set of mass at most one that contains the unit
subgroup of mass one cannot contain a further coset. -/
theorem eq_subgroup_of_mass_le {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul H]
    (du : Measure H) [du.IsMulLeftInvariant] (K : Subgroup H) (hk : MeasurableSet (K : Set H))
    (hvol : du (K : Set H) = 1) (S : Set H) (hs : du S ≤ 1) (h1 : (1 : H) ∈ S)
    (hinv : ∀ t ∈ S, ∀ k ∈ K, t * k ∈ S) : S = K := by
  have hle : (K : Set H) ⊆ S := fun k hk => by simpa using hinv 1 h1 k hk
  refine Set.Subset.antisymm (fun t ht => ?_) hle
  by_contra hn
  let T := (fun g => t⁻¹ * g) ⁻¹' (K : Set H)
  have hd : Disjoint T (K : Set H) := by
    refine Set.disjoint_left.mpr fun g hg hg' => hn ?_
    simpa using K.mul_mem hg' (K.inv_mem (show t⁻¹ * g ∈ K from hg))
  have hts : T ⊆ S := by
    intro g hg
    simpa using hinv t ht (t⁻¹ * g) hg
  have h : du (T ∪ (K : Set H)) ≤ 1 := (measure_mono (Set.union_subset hts hle)).trans hs
  rw [measure_union hd hk, show du T = du (K : Set H) from measure_preimage_mul _ _ _, hvol] at h
  norm_num at h

private theorem integral_preimage {H L : Type*} [MeasurableSpace H] [MeasurableSpace L]
    {f : H → L} (hf : Measurable f) {S : Set L} (hs : MeasurableSet S) (du : Measure H) :
    ∫⁻ t, S.indicator (1 : L → ℝ≥0∞) (f t) ∂du = du (f ⁻¹' S) := by
  rw [← lintegral_indicator_one (hs.preimage hf)]
  exact lintegral_congr fun t => by by_cases h : f t ∈ S <;> simp [h]

namespace RationalLie.ToralCell
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd unipotentScheme_isAffineHom

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {M : IntegralModel ↥𝒪[F] F G}
  {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
  [IsAffineHom (M.cellLevi χ).X.hom]
  {x : Space (M.cellLevi χ)} (A : ToralCell M χ x)

local notation "U" => IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ))
local notation "L" => M.cellLevi χ
local notation "Z" m:arg => leviLie M χ (m⁻¹ • x)

/-- The change in the Lie element along the radical is integral. -/
def integralShift (M : IntegralModel ↥𝒪[F] F G)
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    (z : Space G) : Set (IntegralModel.subgroupFunctorPoints
      (Dynamic.unipotent (M.genericCocharacter χ))) :=
  {t | (t : rationalPoints G)⁻¹ • z - z ∈ lattice M}

omit [LocallyOfFiniteType G.X.hom] in
include A in
theorem shift_volume (du : Measure (U)) [du.IsHaarMeasure]
    (hu : du {t | (t : rationalPoints G) ∈ M.integralPoints} = 1)
    (m : rationalPoints (L)) :
    du (integralShift M χ (Z m)) =
      ENNReal.ofReal (lieDiscriminantFactor F x / lieDiscriminantFactor F (leviLie M χ x)) ∧
    ∀ t : U, (t : rationalPoints G)⁻¹ • (Z m) ∈ lattice M ↔
      (Z m) ∈ lattice M ∧ t ∈ integralShift M χ (Z m) := by
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField A.group A.special
  obtain ⟨_, hlat, _, ⟨dn, _, hdn⟩⟩ := unipotentHaar A.group M A.special χ
  obtain ⟨hc, hb, hp⟩ := parahoricRadical A.group M χ x A.toral du hu dn hdn m
  constructor
  · have hs := hlat.measurableSet
    have h := hp ((lattice M).indicator 1) (measurable_one.indicator hs)
    have hn := (integral_preimage (f := (Subtype.val : unipotentLie M χ → Space G))
      measurable_subtype_coe hs dn).trans hdn
    exact (integral_preimage hc.measurable hs du).symm.trans
      (h.trans ((congrArg (fun y : ℝ≥0∞ => ENNReal.ofReal _ * y) hn).trans (mul_one _)))
  · intro t
    have h := A.split (m⁻¹ • x) _ (hb.mapsTo (Set.mem_univ t))
    rw [add_comm, sub_add_cancel] at h
    exact h

omit [LocallyOfFiniteType G.X.hom] in
include A in
/-- For an integral Levi vector, the shifts outside the integral subgroup
have volume the discriminant ratio minus one. -/
theorem shell_volume (du : Measure (U)) [du.IsHaarMeasure]
    (hu : du {t | (t : rationalPoints G) ∈ M.integralPoints} = 1)
    (m : rationalPoints (L)) (hz : (Z m) ∈ lattice M) :
    du (integralShift M χ (Z m) \ {t | (t : rationalPoints G) ∈ M.integralPoints}) =
      ENNReal.ofReal (lieDiscriminantFactor F x / lieDiscriminantFactor F (leviLie M χ x)) - 1 := by
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField A.group A.special
  obtain ⟨hv, hs⟩ := A.shift_volume du hu m
  have hle : {t : U | (t : rationalPoints G) ∈ M.integralPoints} ⊆ integralShift M χ (Z m) := by
    intro t ht
    exact ((hs t).mp ((smul_mem_lattice M (M.integralPoints.inv_mem ht) _).mpr hz)).2
  have hk : MeasurableSet {t : U | (t : rationalPoints G) ∈ M.integralPoints} :=
    (M.isOpen_integralPoints_localField.preimage continuous_subtype_val).measurableSet
  rw [measure_sdiff hle hk.nullMeasurableSet (by rw [hu]; exact ENNReal.one_ne_top), hv, hu]

include A in
theorem radical_iff (hr : lieDiscriminantFactor F x / lieDiscriminantFactor F (leviLie M χ x) ≤ 1)
    (m : rationalPoints (L)) (t : U) :
    (t : rationalPoints G)⁻¹ • (Z m) ∈ lattice M ↔
      (Z m) ∈ lattice M ∧ (t : rationalPoints G) ∈ M.integralPoints := by
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField A.group A.special
  obtain ⟨_, _, ⟨du, _, hdu⟩, _⟩ := unipotentHaar A.group M A.special χ
  obtain ⟨hv, hs⟩ := A.shift_volume du hdu m
  let K : Subgroup (U) := M.integralPoints.comap (U).subtype
  constructor
  · intro ht
    obtain ⟨hz, ht'⟩ := (hs t).mp ht
    refine ⟨hz, ?_⟩
    have hk : MeasurableSet (K : Set (U)) :=
      (M.isOpen_integralPoints_localField.preimage continuous_subtype_val).measurableSet
    have hle := hv.le.trans ((ENNReal.ofReal_le_ofReal hr).trans_eq ENNReal.ofReal_one)
    have h1 : (1 : U) ∈ integralShift M χ (Z m) := by
      refine ((hs 1).mp ?_).2
      simpa using hz
    have hinv : ∀ u ∈ integralShift M χ (Z m), ∀ k ∈ K, u * k ∈ integralShift M χ (Z m) := by
      intro u hu k hk'
      refine ((hs (u * k)).mp ?_).2
      rw [Subgroup.coe_mul, mul_inv_rev, mul_smul,
        smul_mem_lattice M (M.integralPoints.inv_mem (show (k : rationalPoints G) ∈ M.integralPoints from hk'))]
      exact (hs u).mpr ⟨hz, hu⟩
    have he := eq_subgroup_of_mass_le du K hk hdu _ hle h1 hinv
    rw [he] at ht'
    exact ht'
  · rintro ⟨hz, ht⟩
    exact (smul_mem_lattice M (M.integralPoints.inv_mem ht) _).mpr hz

include A in
/-- On the support of the unit test, an Iwasawa factorization has integral
radical coordinate whenever the normalized discriminant ratio is at most one. -/
theorem integral_of_factor
    (hr : lieDiscriminantFactor F x / lieDiscriminantFactor F (leviLie M χ x) ≤ 1)
    (m : rationalPoints (L)) (t : U) {k : rationalPoints G} (hk : k ∈ M.integralPoints)
    (hg : (rationalPoints.map (M.cellLeviHom χ) m * (t : rationalPoints G) * k)⁻¹ •
      leviLie M χ x ∈ lattice M) : (t : rationalPoints G) ∈ M.integralPoints := by
  rw [mul_inv_rev, mul_inv_rev, mul_smul, smul_mem_lattice M (M.integralPoints.inv_mem hk),
    mul_smul, ← map_inv, leviLie, smul_targetMapLieHom] at hg
  exact ((A.radical_iff hr m t).mp hg).2

end RationalLie.ToralCell
end Langlands.Endoscopy.Weighted
