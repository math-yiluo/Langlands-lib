import Langlands.Global.AdelicNormOneProjectionEnveloping
import Langlands.Global.AdelicCentralProductLogSquareIntegrability
import Langlands.Global.AdelicUniformTemperednessGrowth
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof
import Langlands.Automorphic.GroupSchemeAutomorphicLeftTranslation
import Langlands.Algebra.EnvelopingCenterQuotients

/-! # Extending automorphic norm-one tests by the trivial central character -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Filter
open scoped CategoryTheory.MonObj NNReal TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.PositiveRealTorus

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
  Automorphic.GroupSchemeFunctions RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  {r : ℕ} (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)))
  (hc : IsCentral i)

local notation "A" => AdelicGroupPoints F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "π" => normOneProjection F G T i hi _ e hc
local notation "pt" => positivePointMap F G T i
local notation "pos" => positiveFactor F G T i hi _ e

set_option maxHeartbeats 2200000 in
/-- The actual norm-one projection has polynomially bounded height. -/
theorem exists_adelicHeight_normOneProjection_le {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hN : 0 < N) (hrho : IsClosedSubgroup rho) :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ g : A,
      adelicHeight F G rho (π g).val ≤ B * adelicHeight F G rho g ^ k := by
  classical
  obtain ⟨m, hm, hχ⟩ := exists_characterNorm_full F T i e
  choose χ hχ using hχ
  choose C hC M hM using fun j => exists_characterNorm_le F rho hN hrho (χ j)
  obtain ⟨D, hD, d, hDfull⟩ := exists_adelicHeight_map_full_le F rho hN T i e
  let H := adelicHeight F G rho
  let B := ∏ j, C j
  let K := ∑ j, M j
  let n := m * Module.finrank ℚ F
  have hn : 1 ≤ n := Nat.mul_pos hm Module.finrank_pos
  have hB : 0 ≤ B := Finset.prod_nonneg fun j _ => zero_le_one.trans (hC j)
  refine ⟨D * B ^ d + 1, by positivity, d * K + 1, fun g => ?_⟩
  obtain ⟨y, hy⟩ := fullIntrinsic_surjective F T _ e (pos g)
  let a := pt (pos g)
  let b := π g
  have hb : a * b.val = g := positivePointMap_mul_normOneFactor F G T i hi _ e g
  have hb' : b.val = a⁻¹ * g := normOneFactor_val F G T i hi _ e g
  have hcoord (j : ULift (Fin r)) :
      ((max ((y j : ℝ≥0ˣ) : ℝ≥0) ((y j)⁻¹ : ℝ≥0ˣ).val : ℝ≥0) : ℝ) ≤ C j * H g ^ M j := by
    have hnorm : characterNorm F G (χ j).toMul g = y j ^ n := by
      rw [← hb, map_mul, (mem_normOneSubgroup F G b.val).mp b.property, mul_one,
        show a = pt (pos g) from rfl, ← hy]
      exact hχ j y
    have h := hM j g
    rw [hnorm] at h
    have hle : (1 : ℝ) ≤ ((max (y j : ℝ≥0) ((y j)⁻¹ : ℝ≥0ˣ).val : ℝ≥0) : ℝ) := by
      exact_mod_cast one_le_max_inv (y j)
    exact ((pow_one _).symm.trans_le (pow_le_pow_right₀ hle hn)).trans
      (max_inv_pow_le (y j) n _ h.1 h.2)
  have hsize : ((positiveSize y : ℝ≥0) : ℝ) ≤ B * H g ^ K := by
    unfold positiveSize
    rw [NNReal.coe_prod]
    calc
      _ ≤ ∏ j, C j * H g ^ M j := Finset.prod_le_prod₀ (fun _ _ => NNReal.coe_nonneg _) fun j _ => hcoord j
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have ha : H a ≤ D * ((positiveSize y : ℝ≥0) : ℝ) ^ d := by
    rw [show a = pt (fullIntrinsic F T _ e y) from congrArg pt hy.symm]
    exact hDfull y
  change H b.val ≤ _
  rw [hb']
  calc
    H (a⁻¹ * g) ≤ H a * H g := by
      simpa only [H, adelicHeight_inv] using adelicHeight_mul_le F G rho hN a⁻¹ g
    _ ≤ (D * (B * H g ^ K) ^ d) * H g := by
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_adelicHeight F G rho hN g))
      exact ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NNReal.coe_nonneg _) hsize _) hD)
    _ = D * B ^ d * H g ^ (d * K + 1) := by rw [mul_pow, ← pow_mul, Nat.mul_comm K d, pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg (zero_le_one.trans (one_le_adelicHeight F G rho hN g)) _)

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (K : Subgroup (AdelicGroupPoints F G))

local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "Aut" => IsAutomorphicFunctionOn F G hsmooth hcalc Γ Kinf rho
local notation "S" => InfinitePlotSmoothFunctions F G
local notation "P" => plotSmoothNormOneProjection F G T i hi e hc hsmooth

set_option maxHeartbeats 1300000 in
omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem moderateGrowth_normOneProjection (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {φ : A → ℂ} (hφ : HasModerateGrowthFunction F G rho φ) :
    HasModerateGrowthFunction F G rho (fun y => φ (π y).val) := by
  obtain ⟨B, hB, k, h⟩ := exists_adelicHeight_normOneProjection_le T i hi e hc rho hN hrho
  obtain ⟨D, hD, R, hφ⟩ := hφ
  let c := (N : ℝ) ^ (∑ v : InfinitePlace F, v.mult)
  let u := max R 0
  let s := (k : ℝ) * u
  have hc₀ : 0 < c := by dsimp [c]; positivity
  have hu : 0 ≤ u := le_max_right _ _
  refine ⟨D * c ^ (-R) * B ^ u * c ^ s, by positivity, s, fun y => ?_⟩
  let H := adelicHeight F G rho
  let N₀ := adelicSourceNorm F G rho
  calc
    ‖φ (π y).val‖ ≤ D * N₀ (π y).val ^ R := hφ _
    _ ≤ D * (c ^ (-R) * H (π y).val ^ u) := mul_le_mul_of_nonneg_left
      (StandardParabolicFamily.rpow_adelicSourceNorm_le rho hN R _) hD.le
    _ ≤ D * (c ^ (-R) * (B * H y ^ k) ^ u) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (one_le_adelicHeight F G rho hN _)) (h y) hu)
        (Real.rpow_nonneg hc₀.le _)) hD.le
    _ = D * c ^ (-R) * B ^ u * c ^ s * N₀ y ^ s := by
      have hH : 0 ≤ H y := zero_le_one.trans (one_le_adelicHeight F G rho hN _)
      rw [Real.mul_rpow hB.le (pow_nonneg hH _), ← Real.rpow_natCast_mul hH,
        show (k : ℝ) * u = s from rfl,
        show H y = c * N₀ y from adelicHeight_eq_scalar_mul_sourceNorm F G rho _,
        Real.mul_rpow hc₀.le (adelicSourceNorm_pos F G rho hN _).le]
      ring

/-- Restricting an automorphic function to the norm-one subgroup and extending it
constantly across the positive centre preserves the automorphic conditions. -/
def NormOneAutomorphicExtensionStatement : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  0 < N → IsClosedSubgroup rho → IsCompact (K : Set A) →
  ∀ φ : A → ℂ, Aut φ → Aut (fun g => φ (π g).val)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 4000 in
omit [IsAffineHom G.X.hom] in
theorem normOneAutomorphicExtension :
    NormOneAutomorphicExtensionStatement T i hi e hc rho hsmooth hcalc K := by
  intro hN hrho hK φ hφ
  obtain ⟨hLeft, ⟨hCont, hPlot, L, hL, hLevel⟩, hKfin, hZ, hGrow⟩ := hφ
  let ψ (g : A) := φ (π g).val
  have hψc : Continuous ψ := hCont.comp (continuous_subtype_val.comp (π).continuous)
  have hfix {g : A} (hg : g ∈ normOneSubgroup F G) : (π g).val = g :=
    congrArg Subtype.val (normOneProjection_normOne F G T i hi _ e hc ⟨g, hg⟩)
  let v (b : FiniteAdelicGroupPoints F G) := infinite F G (π (ofFinite F G b)).val
  have hv (b : FiniteAdelicGroupPoints F G) (x : InfiniteAdelicGroupPoints F G) : Commute (v b) x := by
    change Commute (infinite F G ((π (ofFinite F G b) : normOneSubgroup F G) : A)) x
    rw [normOneProjection_apply, normOneFactor_val, map_mul, map_inv, infinite_ofFinite, mul_one]
    have h := ((positivePointMap_commute F G T i hc (pos (ofFinite F G b)) (ofInfinite F G x)).map
      (infinite F G).toMonoidHom).inv_left
    change Commute ((infinite F G (pt (pos (ofFinite F G b))))⁻¹) (infinite F G (ofInfinite F G x)) at h
    rwa [infinite_ofInfinite] at h
  let f (b : FiniteAdelicGroupPoints F G) : S := ⟨_, hPlot b⟩
  let g (b : FiniteAdelicGroupPoints F G) : S := P (plotSmoothLeftTranslation F G (v b) (f b))
  have hSlice (b : FiniteAdelicGroupPoints F G) : functionInfiniteSlice F G ψ b = (g b).val := by
    funext x
    change φ (π (pair F G x b)).val = φ (pair F G (v b * infiniteNormOneProjection F G T i hi e hc x) b)
    rw [normOneProjection_pair, (hv b _).symm.eq]
  refine ⟨?_, ⟨hψc, fun b => (hSlice b).symm ▸ (g b).property, ?_⟩, ?_, ?_,
    moderateGrowth_normOneProjection T i hi e hc rho hN hrho hGrow⟩
  · rintro _ ⟨a, rfl⟩ y
    change φ (π (rational F G a * y)).val = φ (π y).val
    rw [map_mul, normOneProjection_rational]
    exact hLeft _ ⟨a, rfl⟩ _
  · obtain ⟨L₀, hL₀, hSub⟩ := ((finiteAdelicGroupCompactOpenBasis F G).2.mem_iff).mp (hL.mem_nhds L.one_mem)
    refine ⟨L₀.toSubgroup, L₀.isOpen, fun l hl y => ?_⟩
    have hCompact : IsCompact ((L₀.toSubgroup.map (ofFinite F G).toMonoidHom : Subgroup A) : Set A) :=
      hL₀.image (ofFinite F G).continuous
    have ho := compactSubgroup_le_normOneSubgroup F G _ hCompact ⟨l, hl, rfl⟩
    change ofFinite F G l ∈ normOneSubgroup F G at ho
    change φ (π (y * ofFinite F G l)).val = φ (π y).val
    rw [map_mul]
    change φ ((π y).val * (π (ofFinite F G l)).val) = _
    rw [hfix ho]
    exact hLevel l (hSub hl) _
  · let W : Submodule ℂ (A → ℂ) := Submodule.span ℂ (Set.range fun k : Kinf =>
        fun y : A => φ (y * ofInfinite F G k.val))
    let : FiniteDimensional ℂ W := hKfin
    let L : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
      { toFun := fun f y => f (π y).val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    apply Submodule.finiteDimensional_of_le (S₂ := W.map L)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have hk := compactSubgroup_le_normOneSubgroup F G K hK k.property
    change ofInfinite F G k.val ∈ normOneSubgroup F G at hk
    refine ⟨fun y => φ (y * ofInfinite F G k.val), Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    funext y
    change φ ((π y).val * ofInfinite F G k.val) = φ (π (y * ofInfinite F G k.val)).val
    rw [map_mul]
    change _ = φ ((π y).val * (π (ofInfinite F G k.val)).val)
    rw [hfix hk]
  · obtain ⟨J, hJ, hAnn⟩ := hZ
    obtain ⟨θ, hθ⟩ := normOneProjectionEnvelopingCenter F G T i hi e hc hsmooth hcalc
    refine ⟨J.comap θ.toRingHom, ?_, ?_⟩
    · let : Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J) :=
        (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ J)).mp hJ
      exact (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ _)).mpr
        (Langlands.Algebra.quotientFinite_comap θ J)
    · intro z hz b hb
      have hEq : (⟨functionInfiniteSlice F G ψ b, hb⟩ : S) = g b := Subtype.ext (hSlice b)
      rw [hEq, show g b = P (plotSmoothLeftTranslation F G (v b) (f b)) from rfl, hθ]
      have hkill : plotSmoothCenterAction F G hsmooth hcalc (θ z) (f b) = 0 := hAnn _ hz b (hPlot b)
      have hTranslate := plotSmoothEnvelopingAction_leftTranslation hcalc (v b) (θ z).val (f b)
      change plotSmoothCenterAction F G hsmooth hcalc (θ z) (plotSmoothLeftTranslation F G (v b) (f b)) =
        plotSmoothLeftTranslation F G (v b) (plotSmoothCenterAction F G hsmooth hcalc (θ z) (f b)) at hTranslate
      rw [hTranslate, hkill, map_zero, map_zero]

/-- Weighted norm-one data of an automorphic form extend to an actual logarithmically
square-integrable automorphic test with trivial positive central character. -/
def NormOneLogSquareIntegrableExtensionStatement : Prop :=
  have := ‹IsAffineHom G.X.hom›;
  IsConnectedReductive G → IsSplitComponent i → 0 < N → IsClosedSubgroup rho → IsCompact (K : Set A) →
  ∀ φ : A → ℂ, Aut φ →
    (∃ m : ℕ, MemLp (fun q : Q => φ (q.out : normOneSubgroup F G).val /
      (rationalLogHeight F G rho (normOneQuotientInclusion F G q) : ℂ) ^ m)
      2 (normOneRationalQuotientHaarMeasure F G)) →
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc (fun y => φ (π y).val)

set_option maxHeartbeats 1700000 in
theorem normOneLogSquareIntegrableExtension :
    NormOneLogSquareIntegrableExtensionStatement T i hi e hc rho hsmooth hcalc K := by
  intro hG hT hN hrho hK φ hφ hNorm
  let ψ (y : A) := φ (π y).val
  have hψ := normOneAutomorphicExtension T i hi e hc rho hsmooth hcalc K hN hrho hK φ hφ
  apply isLogSquareIntegrableAutomorphicForm_of_normOne hG hN hrho (f := ψ) hψ
  · refine ⟨0, fun a ha y => ?_⟩
    rw [← imageSubgroup_eq_canonicalSubgroup hT] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    change φ (π (pt ⟨a₀, ha₀⟩ * y)).val = _
    rw [map_mul, normOneProjection_positivePointMap, one_mul, map_zero,
      parameterPower, map_zero, LinearMap.zero_apply, Complex.exp_zero, one_mul]
  · obtain ⟨m, hm⟩ := hNorm
    refine ⟨m, hm.ae_eq (Eventually.of_forall fun q => ?_)⟩
    dsimp only [ψ]
    rw [normOneProjection_normOne]

end Langlands.Global.PositiveRealTorus
