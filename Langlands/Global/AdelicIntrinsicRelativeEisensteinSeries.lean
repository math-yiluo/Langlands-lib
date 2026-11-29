import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicRelativeEisensteinShifts
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicIntertwiningConvergenceReduction
import Langlands.Global.AdelicIntertwiningAutomorphyReduction

/-! # Relative Eisenstein series on the intrinsic outer Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions CosetTransfer

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "M" => fam.M Q
local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "inc" => map F M G j
local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ
local notation "P" => fam.P I
local notation "Pₗ" => (low).P L
local notation "pₗ" => (low).p L
local notation "d" => fam.intrinsicNestedParabolicHom hIQ
local notation "A" => AdelicGroupPoints F G
local notation "C" => (fam.relativeSimpleRoots Q → ℝ)
local notation "b[" x "]" => fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm x)

local instance : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
local instance : IsClosedImmersion ((fam.intrinsicStandardFamily Q).p
    (fam.intrinsicStandardIndex Q I hIQ)).hom.hom.left := (low).isClosedImmersion_p L

variable (hI : IsIwasawaCompact (fam.p I) K)
  (hL : IsIwasawaCompact ((fam.intrinsicStandardFamily Q).p (fam.intrinsicStandardIndex Q I hIQ))
    (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom))

/-- The lift to the ambient inner parabolic of a relative outer split point. -/
def liftedRelativeSplitPoint (x : C) : fam.positiveSplitComponent I :=
  fam.splitLift hIQ ⟨b[x], fam.relativeParabolicSplitPoint_mem Q ((fam.relativeSplitCoordinatesEquiv Q).symm x)⟩

local notation "a[" x "]" => fam.liftedRelativeSplitPoint hIQ x

/-- An outer Levi slice of a parameter twist is the intrinsic twist of the slice,
times the character power of the fixed outer split displacement. -/
theorem normalizedRelativeLeviSlice_parameterTwist (x : C) (k : K) (f : A → ℂ)
    (lam : ComplexCharacterParameter F P) :
    fam.normalizedRelativeLeviSlice x k (hI.parameterTwist f lam) =
      parameterPower F P lam (a[x]).val •
        hL.parameterTwist (fam.normalizedRelativeLeviSlice x k f)
          (fam.intrinsicNestedParameterEquiv hIQ lam) := by
  funext m
  obtain ⟨p, u, hu, hm⟩ := hL.exists_eq m
  have hku : inc u * k.val ∈ K := K.mul_mem hu k.property
  have hsplit : fam.relativeSplitAdelicPoint Q x = map F P G (fam.p I) (a[x]).val := by
    rw [liftedRelativeSplitPoint, fam.map_splitLift hIQ]
    exact (fam.map_relativeParabolicSplitPoint Q _).symm
  have hp : inc (map F Pₗ M pₗ p) = map F P G (fam.p I) (map F Pₗ P d p) := by
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, fam.intrinsicNestedParabolicHom_comp hIQ]
  have hheight :
      hI.heightPower lam (fam.relativeSplitAdelicPoint Q x * inc m * k.val) =
        parameterPower F P lam (a[x]).val *
          hL.heightPower (fam.intrinsicNestedParameterEquiv hIQ lam) m := by
    have hm' : fam.relativeSplitAdelicPoint Q x * inc m * k.val =
        map F P G (fam.p I) (a[x]).val *
          (map F P G (fam.p I) (map F Pₗ P d p) * (inc u * k.val)) := by
      rw [hsplit, ← hm, map_mul inc, hp, mul_assoc, mul_assoc]
    rw [hm', hI.heightPower_map_mul]
    congr 1
    rw [IsIwasawaCompact.heightPower, hI.height_mul_right _ hku, hI.height_map,
      IsIwasawaCompact.heightPower, hL.height_eq hu hm]
    change parameterPower F P lam (map F Pₗ P d p) =
      parameterPower F Pₗ (fam.intrinsicNestedParameterEquiv hIQ lam) p
    have he := LinearMap.congr_fun (fam.intrinsicNestedParameterEquiv_toLinearMap hIQ) lam
    change fam.intrinsicNestedParameterEquiv hIQ lam = parameterRestrict d lam at he
    rw [he, parameterPower_parameterRestrict]
  simp only [normalizedRelativeLeviSlice, IsIwasawaCompact.parameterTwist, Pi.smul_apply,
    smul_eq_mul, hheight]
  ring

private theorem rationalLevi_mem_iff_intrinsic (r : RationalGroupPoints F M) :
    inc (rational F M r) ∈ rationalImage F (fam.p I) ↔ rational F M r ∈ rationalImage F pₗ := by
  have hP : SubgroupFunctor.range pₗ = (SubgroupFunctor.range (fam.p I)).comap j := by
    rw [((low).isCompatible L).parabolic_eq, (fam.isCompatible I).parabolic_eq]
    exact ((fam.intrinsicStandardRootData Q).2.2.2 I.val hIQ).1
  constructor
  · rintro ⟨u, hu⟩
    change map F P G (fam.p I) (rational F P u) = inc (rational F M r) at hu
    rw [map_rational_eq_rational, map_rational_eq_rational] at hu
    have hr : r ∈ (SubgroupFunctor.range pₗ).carrier _ := by
      rw [hP, SubgroupFunctor.mem_comap]
      exact ⟨u, rational_injective F G hu⟩
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp hr
    exact ⟨v, (map_rational_eq_rational pₗ v).trans (congrArg (rational F M) hv)⟩
  · rintro ⟨v, hv⟩
    refine ⟨(Pₗ).affinePointsTarget d (CommAlgCat.of F F) v, ?_⟩
    change map F P G (fam.p I) (rational F P ((Pₗ).affinePointsTarget d (CommAlgCat.of F F) v)) =
      inc (rational F M r)
    change map F Pₗ M pₗ (rational F Pₗ v) = rational F M r at hv
    rw [← map_rational_eq_rational, ← map_comp_apply_of_hom,
      fam.intrinsicNestedParabolicHom_comp hIQ, map_comp_apply_of_hom, hv]

private theorem tsum_intrinsicCosets_eq (t : NestedLeviParabolic fam I Q)
    (f : A → ℂ) (hf : IsLeftInvariantUnder F G (rationalImage F (fam.p I)) f) (g : A) :
    (∑' c : ParabolicRationalCosets F pₗ, f (inc (c.out : rationalSubgroup F M).val * g)) =
      t.relativeEisensteinSeries f g := by
  let φ : rationalSubgroup F M →* A := (inc).toMonoidHom.comp (rationalSubgroup F M).subtype
  let A₀ := rationalImage F (t.inclusion ≫ fam.p Q)
  let B₀ := rationalImage F (fam.p Q)
  have hφB (r : rationalSubgroup F M) : φ r ∈ B₀ :=
    rationalImage_comp_le (fam.l Q) (fam.p Q) (by
      obtain ⟨a, ha⟩ := r.property
      exact ⟨a, congrArg inc ha⟩)
  have hpre (r : rationalSubgroup F M) :
      φ r ∈ A₀ ↔ r ∈ parabolicRationalSubgroup F pₗ := by
    obtain ⟨u, hu⟩ := r.property
    have he : r ∈ parabolicRationalSubgroup F pₗ ↔ r.val ∈ rationalImage F pₗ := by
      rw [parabolicRationalSubgroup, Subgroup.mem_subgroupOf, Subgroup.mem_map]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, hv⟩
        exact ⟨v, hv⟩
      · rintro ⟨v, hv⟩
        exact ⟨rational F Pₗ v, ⟨v, rfl⟩, hv⟩
    rw [he]
    change inc r.val ∈ rationalImage F (t.inclusion ≫ fam.p Q) ↔ r.val ∈ rationalImage F pₗ
    rw [← hu, t.inclusion_comp]
    exact fam.rationalLevi_mem_iff_intrinsic hIQ u
  have hsurj (b : A) (hb : b ∈ B₀) : ∃ a ∈ A₀, ∃ r, b = a * φ r := by
    obtain ⟨a, ha, r, hr⟩ := t.exists_mul_leviRational b hb
    exact ⟨a, ha, ⟨rational F M r, ⟨r, rfl⟩⟩, hr⟩
  have hinv : IsLeftInvariantUnder F G A₀ f := by rwa [show A₀ = _ from congrArg (rationalImage F) t.inclusion_comp]
  exact tsum_cosetEquiv φ _ A₀ B₀ hφB hpre hsurj f hinv g

/-- The normalized restriction to the outer Levi of the relative Eisenstein sum
of a twisted inner form is the intrinsic Eisenstein series of the normalized form,
times the fixed character power of the outer split displacement. -/
def IntrinsicRelativeEisensteinSeriesStatement : Prop :=
  ∀ (t : NestedLeviParabolic fam I Q) (f : A → ℂ),
    IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) f →
    ∀ (lam : ComplexCharacterParameter F P) (x : C) (k : K),
      fam.normalizedRelativeLeviSlice x k (t.relativeEisensteinSeries (hI.parameterTwist f lam)) =
        parameterPower F P lam (a[x]).val •
          hL.eisensteinSeries (fam.normalizedRelativeLeviSlice x k f)
            (fam.intrinsicNestedParameterEquiv hIQ lam)

set_option maxHeartbeats 4100000 in
theorem intrinsicRelativeEisensteinSeries :
    fam.IntrinsicRelativeEisensteinSeriesStatement hIQ hI hL := by
  intro t f hf lam x k
  let w := hI.parameterTwist f lam
  have hw : IsLeftInvariantUnder F G (rationalImage F (fam.p I)) w := by
    rintro _ ⟨r, rfl⟩
    exact hI.parameterTwist_map_rational_mul hf (fam.isCompatible I).levi
      (fam.isUnipotentRadical I) lam r
  have htw := fam.normalizedRelativeLeviSlice_parameterTwist hIQ hI hL x k f lam
  funext m
  let g := fam.relativeSplitAdelicPoint Q x * inc m * k.val
  let z := (fam.halfModulus Q (b[x] * map F M (fam.P Q) (fam.l Q) m))⁻¹
  let phase := parameterPower F P lam (a[x]).val
  change z * t.relativeEisensteinSeries w g =
    phase * hL.eisensteinSeries
      (fam.normalizedRelativeLeviSlice x k f) (fam.intrinsicNestedParameterEquiv hIQ lam) m
  rw [← fam.tsum_intrinsicCosets_eq hIQ t w hw]
  unfold IsIwasawaCompact.eisensteinSeries
  rw [← tsum_mul_left (a := z), ← tsum_mul_left (a := phase)]
  apply tsum_congr
  intro c
  let r := (c.out : rationalSubgroup F M).val
  have hnorm : r ∈ normOneSubgroup F M :=
    rationalSubgroup_le_normOneSubgroup F M (c.out : rationalSubgroup F M).property
  have hcentral : Commute (fam.relativeSplitAdelicPoint Q x) (inc r) := by
    unfold relativeSplitAdelicPoint
    exact (PositiveRealTorus.positivePointMap_commute F M (fam.A Q) (fam.a Q)
      (fam.isCompatible Q).splitComponent.1.2 ((fam.relativeSplitCoordinatesEquiv Q).symm x).val r).map inc
  have harg : inc r * g = fam.relativeSplitAdelicPoint Q x * inc (r * m) * k.val := by
    dsimp only [g]
    simp only [map_mul inc, mul_assoc]
    rw [← mul_assoc (inc r), hcentral.symm.eq, mul_assoc]
  have hz : fam.halfModulus Q (b[x] * map F M (fam.P Q) (fam.l Q) (r * m)) =
      fam.halfModulus Q (b[x] * map F M (fam.P Q) (fam.l Q) m) := by
    unfold halfModulus
    rw [InducedInnerProductIntegrable.parameterPower_mul, InducedInnerProductIntegrable.parameterPower_mul,
      InducedInnerProductIntegrable.parameterPower_map_mul_left _ _ hnorm]
  have h := congrFun htw (r * m)
  change fam.normalizedRelativeLeviSlice x k w (r * m) = _ at h
  unfold normalizedRelativeLeviSlice at h
  rw [hz] at h
  rw [harg]
  exact h

end Langlands.Global.StandardParabolicFamily
