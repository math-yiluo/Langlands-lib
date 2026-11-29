import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicIntrinsicRadicalConstantTerm
import Langlands.Global.AdelicWeakConstantTermHalfModulusProof

/-! # Weak constant terms of normalized outer Levi restrictions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSubgroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)

local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance : IsAffine (fam.M Q).X.left := fam.affineM Q
local instance : LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q
local notation "Γᵢ" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (fam.iU I ≫ fam.p I))
local notation "ΓQ" => parabolicQuotientSubgroup F (fam.p Q) (fam.iU Q) (fam.l Q)

variable {K : Subgroup (AdelicGroupPoints F G)}

set_option maxHeartbeats 1200000 in
private def sliceLinear (x : fam.relativeSimpleRoots Q → ℝ) (k : K) :
    (AdelicGroupPoints F G → ℂ) →ₗ[ℂ] (AdelicGroupPoints F (fam.M Q) → ℂ) := by
  let b := fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm x)
  let w (m : AdelicGroupPoints F (fam.M Q)) :=
    (fam.halfModulus Q (b * map F (fam.M Q) (fam.P Q) (fam.l Q) m))⁻¹
  let y (m : AdelicGroupPoints F (fam.M Q)) :=
    fam.relativeSplitAdelicPoint Q x * map F (fam.M Q) G (fam.l Q ≫ fam.p Q) m * k.val
  exact (LinearMap.mulLeft ℂ w).comp (LinearMap.funLeft ℂ ℂ y)

include hIQ in
private theorem mem_parabolicQuotientSubgroup_of_nestedRationalRadical (r : Γᵢ) :
    r.val.val ∈ ΓQ := by
  have hle : SubgroupFunctor.range (fam.iU I ≫ fam.p I) ≤ SubgroupFunctor.range (fam.p Q) :=
    (SubgroupFunctor.range_comp_le _ _).trans ((fam.le_iff_range_le I Q).mp hIQ)
  let : IsClosedImmersion (fam.p Q).hom.hom.left := fam.isClosedImmersion_p Q
  have hsub : rationalImage F (fam.iU I ≫ fam.p I) ≤ ΓQ := by
    rw [← SubgroupFunctor.rangeFactor_comp _ _ hle]
    exact (rationalImage_comp_le _ _).trans (rationalImage_le_parabolicQuotientSubgroup _ _ _
      (fam.isCompatible Q).levi (fam.isUnipotentRadical Q))
  exact hsub ((mem_rationalSubgroup_range_iff (fam.iU I ≫ fam.p I) r.val).mp r.property)

variable {d N dₗ Nₗ : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))
  (hsmoothₗ : SmoothOfRelativeDimension dₗ (fam.M Q).X.hom)
  (Kinfₗ : Subgroup (InfiniteAdelicGroupPoints F (fam.M Q))) (rhoₗ : MatrixRepresentation (fam.M Q) (Fin Nₗ))

set_option maxHeartbeats 1500000 in
/-- The weak term of the normalized outer Levi restriction equals the restriction of the
ambient inner weak term, whenever the two weak terms exist. -/
def IntrinsicWeakConstantTermStatement (K : Subgroup (AdelicGroupPoints F G)) : Prop :=
  ∀ {f g : AdelicGroupPoints F G → ℂ}, fam.IsAutomorphicOn hsmooth Kinf rho Q f →
    fam.IsWeakConstantTerm hsmooth Kinf rho I f g →
      ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K) {v : AdelicGroupPoints F (fam.M Q) → ℂ},
        (low).IsWeakConstantTerm hsmoothₗ Kinfₗ rhoₗ L
          (fam.normalizedRelativeLeviSlice (Q := Q) x k f) v →
        v = fam.normalizedRelativeLeviSlice (Q := Q) x k g

set_option maxHeartbeats 2500000 in
theorem intrinsicWeakConstantTerm (K : Subgroup (AdelicGroupPoints F G)) :
    fam.IntrinsicWeakConstantTermStatement hIQ hsmooth Kinf rho hsmoothₗ Kinfₗ rhoₗ K := by
  classical
  intro f g hf hg x k v hv
  obtain ⟨s, c, hC, rfl⟩ := hg
  obtain ⟨t, b, hB, rfl⟩ := hv
  let eqv := fam.intrinsicNestedParameterEquiv hIQ
  let E := eqv.toEquiv.toEmbedding
  let T := fam.sliceLinear x k
  let cₗ (mu : ComplexCharacterParameter F ((low).P L)) := T (c (eqv.symm mu))
  let unitaryₗ := fun mu : ComplexCharacterParameter F ((low).P L) =>
    parameterRealPart F ((low).P L) mu = 0
  have hOrd := fam.normalizedLeviConstantTerm hIQ K f hf.2.1.1
    (fun r g => hf.1 _ (fam.mem_parabolicQuotientSubgroup_of_nestedRationalRadical hIQ r) g)
    (fun n g => by
      obtain ⟨r, hr⟩ := SubgroupFunctor.mem_range.mp n.property
      exact hf.1 _ (Subgroup.mem_sup_left ⟨r, hr⟩) g) x k
  have hCₗ : ∀ mu ∈ s.map E, (low).HasExponent L mu (cₗ mu) := by
    intro mu hmu
    obtain ⟨lam, hlam, rfl⟩ := Finset.mem_map.mp hmu
    change (low).HasExponent L (eqv lam) (T (c (eqv.symm (eqv lam))))
    rw [eqv.symm_apply_apply]
    exact fam.hasExponent_normalizedRelativeLeviSlice hIQ x k (hC.exponent lam hlam)
  have hSum : ∑ mu ∈ t, b mu = ∑ mu ∈ s.map E, cₗ mu := by
    calc
      _ = (low).constantTerm L (T f) := hB.sum_eq.symm
      _ = T (fam.constantTerm I f) := hOrd
      _ = _ := by
        rw [hC.sum_eq, map_sum, Finset.sum_map]
        exact Finset.sum_congr rfl fun lam _ => by
          change T (c lam) = T (c (eqv.symm (eqv lam)))
          rw [eqv.symm_apply_apply]
  have hFilter : (s.map E).filter unitaryₗ =
      (s.filter (fun lam => parameterRealPart F (fam.P I) lam = 0)).map E := by
    ext mu
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨lam, hlam, rfl⟩, hmu⟩
      exact ⟨lam, ⟨hlam, (fam.intrinsicNestedParameterEquiv_realPart_zero_iff hIQ lam).mp hmu⟩, rfl⟩
    · rintro ⟨lam, ⟨hlam, hmu⟩, rfl⟩
      exact ⟨⟨lam, hlam, rfl⟩, (fam.intrinsicNestedParameterEquiv_realPart_zero_iff hIQ lam).mpr hmu⟩
  change (low).unitaryExponentSum L t b = T (fam.unitaryExponentSum I s c)
  calc
    _ = ∑ mu ∈ (s.map E).filter unitaryₗ, cₗ mu :=
      (low).sum_filter_eq_of_hasExponent L t (s.map E) b cₗ hB.exponent hCₗ hSum unitaryₗ
    _ = _ := by
      rw [hFilter, Finset.sum_map, unitaryExponentSum, map_sum]
      exact Finset.sum_congr rfl fun lam _ => by
        change T (c (eqv.symm (eqv lam))) = T (c lam)
        rw [eqv.symm_apply_apply]

set_option maxHeartbeats 1800000 in
/-- To restrict a nested weak term, first discard the ambient outer nonunitary summands.
The inner constant terms of those summands contribute no unitary labels. -/
theorem intrinsicWeakConstantTerm_of_nested_decompositions
    {f gQ gI : AdelicGroupPoints F G → ℂ}
    (hf : Continuous f) (hInv : IsLeftInvariantUnder F G (AdelicGroupPoints.rationalSubgroup F G) f)
    {s : Finset (ComplexCharacterParameter F (fam.P Q))}
    {c : ComplexCharacterParameter F (fam.P Q) → AdelicGroupPoints F G → ℂ}
    (hC : fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho Q (fam.constantTerm Q f) s c)
    (hgQ : gQ = fam.unitaryExponentSum Q s c)
    (hgI : fam.IsWeakConstantTerm hsmooth Kinf rho I f gI)
    (hDec : ∀ lam ∈ s, ∃ t b,
      fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho I (fam.constantTerm I (c lam)) t b)
    (x : fam.relativeSimpleRoots Q → ℝ) (k : K) {v : AdelicGroupPoints F (fam.M Q) → ℂ}
    (hv : (low).IsWeakConstantTerm hsmoothₗ Kinfₗ rhoₗ L
      (fam.normalizedRelativeLeviSlice (Q := Q) x k gQ) v) :
    v = fam.normalizedRelativeLeviSlice (Q := Q) x k gI := by
  have hQ : fam.IsWeakConstantTerm hsmooth Kinf rho Q f gQ := ⟨s, c, hC, hgQ⟩
  have hI := fam.isWeakConstantTerm_of_nested_decompositions hsmooth Kinf rho hIQ
    standardNestedHalfModulusCompatibility hf hInv hC hgQ hgI hDec
  exact fam.intrinsicWeakConstantTerm hIQ hsmooth Kinf rho hsmoothₗ Kinfₗ rhoₗ K
    hQ.isAutomorphicOn hI x k hv

end Langlands.Global.StandardParabolicFamily
