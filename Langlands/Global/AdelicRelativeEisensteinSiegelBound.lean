import Langlands.Global.AdelicNestedSiegelTorusCoordinates
import Langlands.Global.AdelicRelativeEisensteinContinuation
import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeReduction
import Langlands.Global.AdelicEisensteinUniformTemperednessStatement

/-! # Transferring a Siegel bound from a Levi to a relative Eisenstein series -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus AdelicSiegelFactors
  AdelicGroupPoints.ParabolicIwasawaMeasure
  Automorphic.GroupSchemeFunctions
open InducedInnerProductIntegrable (continuous_parameterPower)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hKJ : IsIwasawaCompact (fam.p J) K)

local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "U" => fam.U J
local notation "MG" => fam.l J ≫ fam.p J
local notation "GA" => AdelicGroupPoints F G
local notation "MA" => AdelicGroupPoints F M
local notation "mG" => map F M G MG
local notation "uG" => map F U G (fam.iU J ≫ fam.p J)
local notation "half" => fun y : MA => fam.halfModulus J (map F M P (fam.l J) y)
private local instance : IsAffineHom (M).X.hom := (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

include hKJ in
/-- Compact ambient right factors have Levi components in a single compact set.
After left multiplication by a Levi point one can retain the same right compact
factor, and the Levi component is multiplied by that point. -/
theorem exists_compact_leviFactors {Ω : Set GA} (hΩ : IsCompact Ω) :
    ∃ Y : Set MA, IsCompact Y ∧ ∀ w ∈ Ω, ∃ y ∈ Y, ∃ k : K, ∀ s : MA,
      ∃ u : AdelicGroupPoints F U, mG s * w = uG u * (mG (s * y) * k.val) := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
    fam.isIso_subgroupMultiplication_levi_radical J
  let p := map F P G (fam.p J)
  let E := coordinates (fam.p J) (fam.iU J) (fam.l J) (fam.isUnipotentRadical J)
  let A := p ⁻¹' (Ω * (K : Set GA))
  let Y := (fun q => (E.symm q).2) '' A
  have hA : IsCompact A := (isClosedEmbedding_map F P G (fam.p J)).isCompact_preimage
    (hΩ.mul hKJ.isCompact)
  refine ⟨Y, hA.image (continuous_snd.comp E.symm.continuous), fun w hw => ?_⟩
  obtain ⟨q, k, hk, hq⟩ := hKJ.exists_eq w
  have hq' : p q = w * k⁻¹ := (eq_mul_inv_iff_mul_eq).mpr hq
  have hqA : q ∈ A := by
    change p q ∈ Ω * (K : Set GA)
    rw [hq']
    exact Set.mul_mem_mul hw (K.inv_mem hk)
  let x := E.symm q
  have hx : E x = q := E.apply_symm_apply q
  obtain ⟨u, hu⟩ := x.1.property
  have hu' : uG u = x.1.val := hu
  have hpq : p q = uG u * mG x.2 := by
    rw [← hx]
    have h := map_coordinates (fam.p J) (fam.iU J) (fam.l J) (fam.isUnipotentRadical J) x
    change p (E x) = x.1.val * p (map F M P (fam.l J) x.2) at h
    rw [hu', map_comp_apply_of_hom]
    exact h
  refine ⟨x.2, ⟨q, hqA, rfl⟩, ⟨k, hk⟩, fun s => ?_⟩
  let v := map F M P (fam.l J) s
  have hnr : v * map F U P (fam.iU J) u * v⁻¹ ∈ (SubgroupFunctor.range (fam.iU J)).carrier _ :=
    (fam.isUnipotentRadical J).1.isNormal _ v _ (Subgroup.mem_top _) ⟨u, rfl⟩
  obtain ⟨u', hu'⟩ := SubgroupFunctor.mem_range.mp hnr
  have hconj : uG u' = mG s * uG u * (mG s)⁻¹ := by
    change map F U P (fam.iU J) u' = v * map F U P (fam.iU J) u * v⁻¹ at hu'
    simpa only [p, v, ← map_comp_apply_of_hom, map_mul, map_inv] using congrArg p hu'
  refine ⟨u', ?_⟩
  change mG s * w = uG u' * (mG (s * x.2) * k)
  change p q * k = w at hq
  rw [← hq, hpq, hconj, map_mul]
  group

variable {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "σG" => adelicLogHeight F G rho
local notation "σM" => adelicLogHeight F M (rho.restrict MG)

private theorem logHeight_levi (x : MA) : σM x = σG (mG x) := by
  have h := congrArg (fun v : AdelicGL F N => 1 + Real.log (max 1 (AdelicMatrixHeight.sourceNorm F N v)))
    (show RepresentationGrowth.adelicMatrix F M (rho.restrict MG) x =
      RepresentationGrowth.adelicMatrix F G rho (mG x) by
        change GeneralLinearGroupPoints.adelicHomeomorph F N
            ((M).affinePointsTarget (MG ≫ rho) (CommAlgCat.of F (Adeles F)) x) =
          GeneralLinearGroupPoints.adelicHomeomorph F N
            (G.affinePointsTarget rho (CommAlgCat.of F (Adeles F)) (mG x))
        congr 1)
  exact h

variable {T₀ T₁ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T) (jM : T₁ ⟶ fam.T)

local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "aM" => positiveMap F M fam.T (fam.torus J) T₁ jM
local notation "δG" => siegelModulus F G fam.T fam.i fam.ν T₀ j
local notation "δM" => siegelModulus F M fam.T (fam.torus J) fam.ν T₁ jM
local notation "chG" => weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν
local notation "chM" => weakSimpleRootChamber F T₁ fam.T jM M (fam.torus J) fam.ν

/-- A finite relative Eisenstein evaluation formula transports uniform logarithmic
Siegel bounds of its Levi functions to the ambient group at the same degree. -/
def RelativeEisensteinSiegelBoundStatement : Prop :=
  IsClosedSubgroup rho →
  IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
  IsSiegelAlgebraicSetup F M fam.T (fam.torus J) fam.ν T₁ jM →
  ∀ (X : Type) (D : Set X) (n m : ℕ)
    (S : X → GA → ℂ) (E : Fin n → X → MA → ℂ) (c : K → Fin n → ℂ),
    (∀ i, Continuous fun k => c k i) →
    (∀ x ∈ D, ∀ (u : AdelicGroupPoints F U) (y : MA) (k : K),
      S x (uG u * (mG y * k.val)) = half y * ∑ i, c k i * E i x y) →
    ∀ (t : ℝ≥0ˣ),
      (∀ Y : Set MA, IsCompact Y → ∃ B : ℝ, ∀ i, ∀ x ∈ D,
        ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F M,
          ∀ b ∈ chM t, ∀ y ∈ Y,
            ‖E i x (z * aM b * y)‖ ≤ B * Real.sqrt (δM b) * σM (z * aM b * y) ^ m) →
      ∀ Ω : Set GA, IsCompact Ω → ∃ B : ℝ, ∀ x ∈ D,
        ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
          ∀ a ∈ chG t, ∀ w ∈ Ω,
            ‖S x (z * aG a * w)‖ ≤ B * Real.sqrt (δG a) * σG (z * aG a * w) ^ m

include hKJ in
set_option maxHeartbeats 3000000 in
theorem relativeEisensteinSiegelBound : fam.RelativeEisensteinSiegelBoundStatement J (K := K) rho j jM := by
  intro hrho hG hM X D n m S E c hc hvalue t hE Ω hΩ
  obtain ⟨Y, hY, hy⟩ := fam.exists_compact_leviFactors J hKJ hΩ
  obtain ⟨B, hB⟩ := hE Y hY
  obtain ⟨L, hL, hheight⟩ := exists_adelicLogHeight_mul_le rho hrho
    (hΩ.inv.mul (hY.image (map F M G MG).continuous))
  obtain ⟨A, hA⟩ := hY.exists_bound_of_continuousOn
    (((continuous_parameterPower (halfModulusParameter F P)).comp
      (map F M P (fam.l J)).continuous).continuousOn)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKJ.isCompact
  have hC₀ (i : Fin n) := isCompact_univ.exists_bound_of_continuousOn (hc i).continuousOn
  choose C hC using hC₀
  refine ⟨|A| * (∑ i, |C i| * |B|) * L ^ m, fun x hx z hz a ha w hw => ?_⟩
  obtain ⟨zM, hzM, b, hb, ht, hδ⟩ := fam.nestedSiegelTorusCoordinates J j jM hG hM t z hz a ha
  let s := zM * aM b
  obtain ⟨y, hyY, k, hprod⟩ := hy w hw
  obtain ⟨u, hu⟩ := hprod s
  let g := z * aG a * w
  have hg : g = mG s * w := congrArg (· * w) ht
  have hpoint : mG (s * y) = g * (w⁻¹ * mG y) := by rw [hg, map_mul]; group
  have hh : σM (s * y) ≤ L * σG g := by
    rw [fam.logHeight_levi J rho, hpoint]
    exact hheight g _ (Set.mul_mem_mul (Set.inv_mem_inv.mpr hw) ⟨y, hyY, rfl⟩)
  have hsum : ‖∑ i, c k i * E i x (s * y)‖ ≤
      (∑ i, |C i| * |B|) * (Real.sqrt (δM b) * σM (s * y) ^ m) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    have hi : ‖E i x (s * y)‖ ≤ |B| * Real.sqrt (δM b) * σM (s * y) ^ m :=
      (hB i x hx zM hzM b hb y hyY).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
          (pow_nonneg (zero_le_one.trans (one_le_adelicLogHeight _ _)) _))
    simpa only [mul_assoc] using
      mul_le_mul ((hC i k (Set.mem_univ _)).trans (le_abs_self _)) hi (norm_nonneg _) (abs_nonneg _)
  have hYhalf : ‖half y‖ ≤ |A| := (hA y hyY).trans (le_abs_self _)
  have hnonneg : 0 ≤ ∑ i, |C i| * |B| :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hδ' : ‖half s‖ * Real.sqrt (δM b) = Real.sqrt (δG a) := hδ
  change ‖S x g‖ ≤ _
  rw [hg, hu, hvalue x hx, norm_mul]
  have hhalf : half (s * y) = half s * half y := by
    simp only [halfModulus, map_mul, parameterPower_mul]
  rw [hhalf, norm_mul]
  calc
    _ ≤ (‖half s‖ * |A|) *
          ((∑ i, |C i| * |B|) * (Real.sqrt (δM b) * σM (s * y) ^ m)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hYhalf (norm_nonneg _)) hsum
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    _ = (|A| * (∑ i, |C i| * |B|) * Real.sqrt (δG a)) * σM (s * y) ^ m := by
      rw [← hδ']
      ring
    _ ≤ (|A| * (∑ i, |C i| * |B|) * Real.sqrt (δG a)) * (L * σG g) ^ m := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_adelicLogHeight _ _)) hh m)
        (mul_nonneg (mul_nonneg (abs_nonneg _) hnonneg) (Real.sqrt_nonneg _))
    _ = _ := by rw [mul_pow]; ring

/-- On a compact real parameter family, uniform temperedness supplies a common
Levi bound for finitely many continuations after any real linear parameter map. -/
theorem finiteContinuationSiegelBound
    (htemp : EisensteinUniformTemperednessStatement)
    {Q H V : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom] [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (p : Q ⟶ M) [IsClosedImmersion p.hom.hom.left]
    (iV : V ⟶ Q) (l : H ⟶ Q) (a : A.toGrp ⟶ H) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    {KM : Subgroup MA} (hKM : IsIwasawaCompact p KM) (hKmax : IsMaximalCompactSubgroup F M KM)
    (hrhoM : IsClosedSubgroup (rho.restrict MG))
    {n d : ℕ} (e : (Fin d → ℝ) →ₗ[ℝ] RealCharacterParameter F Q) (C : Set (Fin d → ℝ)) (hC : IsCompact C)
    (v : Fin n → MA → ℂ) (E : Fin n → ComplexCharacterParameter F Q → MA → ℂ)
    (D : Set (ComplexCharacterParameter F Q))
    (hv : ∀ i, IsSquareIntegrableInducedForm KM hKM.isCompact (rho.restrict MG) (fam.leviSmooth J)
      (adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)) p iV l (v i))
    (hE : IsEisensteinContinuation hKM r hA hT v E D)
    (hsetup : IsSiegelAlgebraicSetup F M fam.T (fam.torus J) fam.ν T₁ jM) (t : ℝ≥0ˣ) :
    ∃ m : ℕ, ∀ Y : Set MA, IsCompact Y → ∃ B : ℝ, ∀ i, ∀ x ∈ C,
      ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F M, ∀ b ∈ chM t, ∀ y ∈ Y,
        ‖E i (imaginaryParameter F Q (e x)) (z * aM b * y)‖ ≤
          B * Real.sqrt (δM b) * σM (z * aM b * y) ^ m := by
  let hM := (fam.isCompatible J).levi.isConnectedReductive
  let : Module.Finite ℤ (rationalCharacters Q) := (r.rationalCharacters_free_finite hM).2
  let : FiniteDimensional ℝ (RealCharacterParameter F Q) := Module.Finite.base_change ℤ ℝ _
  let : Module.Free ℝ (RealCharacterParameter F Q) := Module.Free.of_divisionRing ℝ _
  let dim := Module.finrank ℝ (RealCharacterParameter F Q)
  let chart : (Fin dim → ℝ) ≃ₗ[ℝ] RealCharacterParameter F Q :=
    (Module.finBasis ℝ (RealCharacterParameter F Q)).equivFun.symm
  let pmap := chart.symm.toLinearMap.comp e
  have hCc : IsCompact (pmap '' C) := hC.image pmap.continuous_of_finiteDimensional
  have htemp' (i : Fin n) := htemp F M Q H V A p iV l a r hA hT hM hV
    KM hKM (rho.restrict MG) (fam.leviSmooth J)
    (adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)) (v i) hKmax hrhoM (hv i)
    (E i) D hE.1 (hE.2.1 i) (hE.2.2 i) dim chart (pmap '' C) hCc
  choose deg hdeg using htemp'
  let m := ∑ i, deg i
  refine ⟨m, fun Y hY => ?_⟩
  have hbound (i : Fin n) :=
    hdeg i fam.T (fam.torus J) fam.ν T₁ jM hsetup t Y hY
  choose B hB using hbound
  let Bsum := ∑ i, |B i|
  have hBV (i : Fin n) : |B i| ≤ Bsum :=
    Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hm (i : Fin n) : deg i ≤ m :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (deg i)) (Finset.mem_univ i)
  refine ⟨Bsum, fun i x hx z hz b hb y hy => ?_⟩
  have h := hB i (pmap x) ⟨x, hx, rfl⟩ z hz b hb y hy
  have he : chart (pmap x) = e x := chart.apply_symm_apply _
  rw [he] at h
  refine h.trans ?_
  have hσ := one_le_adelicLogHeight (rho.restrict MG) (z * aM b * y)
  calc
    _ ≤ |B i| * Real.sqrt (δM b) * σM (z * aM b * y) ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
        (pow_le_pow_right₀ hσ (hm i)) (pow_nonneg (zero_le_one.trans hσ) _)
        (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    _ ≤ Bsum * Real.sqrt (δM b) * σM (z * aM b * y) ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hBV i) (Real.sqrt_nonneg _))
        (pow_nonneg (zero_le_one.trans hσ) _)

end Langlands.Global.StandardParabolicFamily
