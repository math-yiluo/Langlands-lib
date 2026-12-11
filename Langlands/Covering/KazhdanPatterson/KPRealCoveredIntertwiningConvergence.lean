import Langlands.Covering.GenuineBorelIntertwiningTorusLaw
import Langlands.Covering.KazhdanPatterson.KPAdelicRealAngleChart
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceUpperLift
import Langlands.Covering.KazhdanPatterson.KPCoveredLocalIntertwiningComposition
import Langlands.Covering.KazhdanPatterson.KPRealCorootWeights
import Langlands.Global.RankinSelberg.RealIwasawa
import Langlands.Group.ClosedPolarCompact
import Langlands.Representation.NormalizedIntertwining.Archimedean.PositiveIntertwiningConvergence

/-! # Absolute convergence of real covered intertwining integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open MeasureTheory NumberField Langlands.Archimedean Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.RankinSelbergGlobal.RealIwasawa
open Langlands.NormalizedIntertwining.Archimedean.SphericalWeight
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open scoped Classical NNReal

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
local notation "diag" => GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)

private theorem full_realPlace_unit (x : ℝˣ) :
    ((IdeleAbsoluteValue.full K ((Pᵥ).unitIdele.toMonoidHom x) : ℝ≥0) : ℝ) = ‖(x : ℝ)‖ := by
  change ((IdeleAbsoluteValue.full K (infiniteIdeleInclusion K v
    (Units.map (Pᵥ).ringEquiv.symm.toMonoidHom x)) : ℝ≥0) : ℝ) = _
  rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hv.mult_eq_one, pow_one]
  change ‖(Pᵥ).ringEquiv.symm (x : ℝ)‖ = _
  rw [← (Pᵥ).norm_ringEquiv, RingEquiv.apply_symm_apply]

private def expDiag (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝˣ :=
  Units.mk0 (Real.exp (y i)) (Real.exp_pos _).ne'

private theorem torus_eq_diagonal (y : Fin (m + 1) → ℝ) :
    torus y = Iwasawa.diagonalUnits (expDiag y) := Units.ext rfl

private theorem isCompact_realOrthogonal :
    IsCompact (unitaryCompact ℝ (m + 1) : Set (GeneralLinear (m + 1) ℝ)) := by
  have h := Langlands.Group.MatrixPolarCompact.isCompact_unitarySubgroup
    (MonoidHom.id (GeneralLinear (m + 1) ℝ)) Topology.IsClosedEmbedding.id
  convert h using 1
  ext g
  exact (Langlands.Group.MatrixPolarCompact.mem_unitarySubgroup
    (MonoidHom.id (GeneralLinear (m + 1) ℝ)) g).symm

/-- On the common strictly dominant chamber, an inducing section's inversion-coordinate
integrals converge absolutely for every inverse Weyl lift and every evaluation point at a real
place. The section is invariant under the canonical local upper lift. -/
def KPRealCoveredIntertwiningConvergenceStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  IsLocalHomeomorph p → ∀ (hA : ∀ a : A, a ^ n = 1),
  let W := (Pᵥ).coveredFactor p
  let q := (Pᵥ).coveredFactorProjection p
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let L := (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)
    q ((Pᵥ).coveredFactorProjection_surjective p hsurj) ((Pᵥ).coveredFactorProjection_ker_le_center p hc)
    ((Pᵥ).coveredFactorProjection_ker_pow p hk)).default.val
  ∀ (ω : M →* ℂˣ) (l : Fin (m + 1) → ℝ), IsKPEisensteinExponent D c ω l →
    (∀ i j : Fin (m + 1), i < j → l j < l i) →
    ∀ f : E → ℂ, Continuous f → IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c) ω f →
      (∀ u g, f (W.subtype (L u) * g) = f g) ∧
      ∀ (s : Equiv.Perm (Fin (m + 1))) (b : W), q b = (permutation (m + 1) ℝ s)⁻¹ →
        ∀ g, Integrable (kpCoveredLocalIntertwiningIntegrand L W.subtype s b f g)
          (Measure.pi fun _ : InversionRoot s => volume)

set_option maxHeartbeats 1500000 in
theorem kpRealCoveredIntertwiningConvergence : KPRealCoveredIntertwiningConvergenceStatement D c hv U := by
  intro hp hA
  dsimp only
  intro ω l hl hdom f hfc hf
  let P := (Pᵥ)
  let W := P.coveredFactor p
  let q := P.coveredFactorProjection p
  let ι := W.subtype
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hq := P.coveredFactorProjection_surjective p hsurj
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let B := borelUnipotentSplitting hc hk (NeZero.pos n) hsurj
  let L := (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)
    q hq (P.coveredFactorProjection_ker_le_center p hc) (P.coveredFactorProjection_ker_pow p hk)).default
  have hι (z : W) : p (ι z) = P.inclusion (m + 1) (q z) :=
    (P.inclusion_coveredFactorProjection p z).symm
  have hLB (u : upperUnipotent (m + 1) ℝ) : ι (L.val u) = B.val (P.upperUnipotentInclusion u) :=
    DFunLike.congr_fun (kpArchimedeanPlaceUpperLift P p n (NeZero.pos n) hsurj hc hk) u
  have hU (u : upperUnipotent (m + 1) ℝ) (g : E) : f (ι (L.val u) * g) = f g := by
    rw [hLB]
    exact invariant_borelLift_of_block U B.val (isCompatibleBorelLift_splitting U (NeZero.pos n) hc hk hsurj)
      f (fun h x => hf.2 h x) _ g
  refine ⟨hU, ?_⟩
  intro s b hb g
  change q b = _ at hb
  let e (i : Fin (m + 1)) := l i + borelRho (m + 1) i
  have hnorm_diag (z : M) (a : Fin (m + 1) → Ideles K) (hz : p z = diag a) (y : E) :
      ‖f ((z : E) * y)‖ = (∏ i, ((IdeleAbsoluteValue.full K (a i) : ℝ≥0) : ℝ) ^ e i) * ‖f y‖ := by
    have ha (i : Fin (m + 1)) := IdeleAbsoluteValue.full_pos K (a i)
    rw [hf.1 z y, norm_mul, norm_mul, hl z a hz, borelHalfModulus_of_map_eq_diagonal _ hz,
      Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (ha i) _).le),
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (Real.rpow_add (ha i) _ _).symm
  have hnorm {x y : E} (h : p x = p y) : ‖f x‖ = ‖f y‖ := by
    have hz : p (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    let z : M := ⟨x * y⁻¹, by
      change p (x * y⁻¹) ∈ kpPowerCenterImage K (m + 1) n c
      exact hz.symm ▸ (kpPowerCenterImage K (m + 1) n c).one_mem⟩
    have he := hnorm_diag z 1 (by simpa only [map_one] using hz) y
    simpa [z] using he
  let N (a : AdelicGL K (m + 1)) : ℝ := ‖f (hsurj a).choose‖
  have hN (y : E) : N (p y) = ‖f y‖ := hnorm (hsurj (p y)).choose_spec
  have hNc : Continuous N := by
    apply (hp.isOpenMap.isQuotientMap hp.continuous hsurj).continuous_iff.mpr
    rw [show N ∘ p = fun y => ‖f y‖ from funext hN]
    exact hfc.norm
  have hPc : Continuous (P.inclusion (m + 1)) := continuous_subtype_val.comp P.inclusionHomeomorph.continuous
  let Ng (x : GeneralLinear (m + 1) ℝ) : ℝ := N (P.inclusion (m + 1) x * p g)
  have hNg : Continuous Ng := hNc.comp (hPc.mul continuous_const)
  have hNg_apply (z : W) : Ng (q z) = ‖f (ι z * g)‖ := by
    dsimp only [Ng]
    rw [← hι, ← map_mul, hN]
  obtain ⟨C, hC⟩ := isCompact_realOrthogonal (m := m) |>.exists_bound_of_continuousOn hNg.continuousOn
  have hbound (z : W) : ‖f (ι z * g)‖ ≤ sphericalWeight e (q z) * C := by
    let y := alpha (q z)
    let u := npart (q z)
    let k := kpart (q z)
    obtain ⟨d, hd⟩ := hq (torus y)
    obtain ⟨κ, hκ⟩ := hq k.val
    let a (i : Fin (m + 1)) := P.unitIdele.toMonoidHom (expDiag y i)
    have hda : p (ι d) = diag a := by rw [hι, hd, torus_eq_diagonal, P.inclusion_diagonalUnits]
    have hdpow : a = (fun i => P.unitIdele.toMonoidHom (expDiag (fun j => y j / n) i)) ^ n := by
      funext i
      rw [Pi.pow_apply, ← map_pow]
      change P.unitIdele.toMonoidHom (expDiag y i) =
        P.unitIdele.toMonoidHom (expDiag (fun j => y j / n) i ^ n)
      apply congrArg P.unitIdele.toMonoidHom
      apply Units.ext
      change Real.exp (y i) = Real.exp (y i / n) ^ n
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    have hdM : ι d ∈ M := by
      change p (ι d) ∈ kpPowerCenterImage K (m + 1) n c
      rw [hda, hdpow]
      exact diagonalMatrixUnits_pow_mem_kpPowerCenterImage c _
    have hz : q (L.val u * d * κ) = q z := by
      rw [map_mul, map_mul, L.property, hd, hκ]
      exact npart_mul_torus_mul_kpart (q z)
    have hn' : ‖f (ι z * g)‖ = ‖f (ι d * (ι κ * g))‖ := by
      rw [← hNg_apply, ← hz, hNg_apply, map_mul, map_mul, mul_assoc (ι (L.val u)),
        mul_assoc (ι (L.val u)), hU, mul_assoc]
    have hw : sphericalWeight e (q z) = ∏ i, ‖(expDiag y i : ℝ)‖ ^ e i := by
      have hm := congrArg Units.val (npart_mul_torus_mul_kpart (q z)).symm
      have hs := sphericalWeight_eq e (b := (u.val * torus y).val) (κ := k.val.val)
        hm (isPosUpper_unipotent_mul_torus u y).1 (Matrix.mem_unitaryGroup_iff.mp k.2)
      rw [hs]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Units.val_mul, torus_val, Matrix.mul_diagonal, u.2.2 i, one_mul]
      rfl
    rw [hn', hnorm_diag ⟨ι d, hdM⟩ a hda, hw, ← hNg_apply, hκ]
    have ha (i : Fin (m + 1)) :
        ((IdeleAbsoluteValue.full K (a i) : ℝ≥0) : ℝ) = ‖(expDiag y i : ℝ)‖ :=
      full_realPlace_unit hv (expDiag y i)
    rw [Finset.prod_congr rfl fun i _ => congrArg (· ^ e i) (ha i)]
    have hkC : Ng k.val ≤ C := (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hC k.val k.2)
    exact mul_le_mul_of_nonneg_left hkC
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have he : RootCondition ℝ s e := by
    intro i j hij _
    have h := hdom i j hij
    simp only [Module.finrank_self, Nat.cast_one, one_mul, e, borelRho]
    linarith
  let a (x : InversionRoot s → ℝ) : upperUnipotent (m + 1) ℝ :=
    ⟨((inversionCoordinates (F := ℝ) s).symm x).val,
      inversionUnipotent_le_upperUnipotent s ((inversionCoordinates (F := ℝ) s).symm x).property⟩
  have ha : Continuous a := (continuous_subtype_val.comp (inversionCoordinates (F := ℝ) s).symm.continuous).subtype_mk _
  let φ (x : InversionRoot s → ℝ) := sphericalWeight e ((permutation (m + 1) ℝ s)⁻¹ * (a x).val)
  have hφ : Integrable φ (Measure.pi fun _ => volume) := by
    have hφc : Continuous φ := (continuous_sphericalWeight e).comp
      (continuous_const.mul (continuous_subtype_val.comp ha))
    refine ⟨hφc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (sphericalWeight_pos e _).le)]
    simpa only [positiveIntegral, mul_one] using positiveIntegral_spherical_lt_top volume s he 1
  have hPu : Continuous P.upperUnipotentInclusion := (hPc.comp continuous_subtype_val).subtype_mk _
  have hLc : Continuous (fun u => ι (L.val u)) := by
    simp only [hLB]
    exact (continuous_borelUnipotentSplitting (NeZero.pos n) hc hk hsurj hp).comp hPu
  have hc' : Continuous (kpCoveredLocalIntertwiningIntegrand L.val ι s b f g) := by
    change Continuous (fun x => f (ι (b * L.val (a x)) * g))
    simp only [map_mul]
    exact hfc.comp ((continuous_const.mul (hLc.comp ha)).mul continuous_const)
  refine (hφ.mul_const C).mono' hc'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h := hbound (b * L.val (a x))
  rwa [map_mul q, hb, L.property] at h

end Langlands.KazhdanPatterson
