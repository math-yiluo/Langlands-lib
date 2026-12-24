import Langlands.Endoscopy.Weighted.FacetOriginModel
import Langlands.GroupScheme.IntegralModel.CongruencePowers
import Langlands.GroupScheme.IntegralModel.AdicCongruenceTopology
import Langlands.GroupScheme.Rational.ScalarExtensionTopology

/-! # Powers of conjugated Galois translates of the reduction kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology IsLocalRing
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.GroupScheme.IntegralModel

section Algebra

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)

local instance modelAffine : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom

omit [IsLocalRing R] in
private theorem section_mod_iff (I : Ideal R) (x : M.integralSections) :
    Lie.affineMap M.group (Algebra.ofId R (R ⧸ I)) (AffineWeil.sectionsCoeffEquiv R M.group x) = 1 ↔
      ∀ a, M.integralCoordinateAlgHom x a - M.integralCoordinateAlgHom 1 a ∈ I := by
  let f := Lie.affineMap M.group (Algebra.ofId R (R ⧸ I))
  let e := AffineWeil.sectionsCoeffEquiv R M.group
  let E := affineSchemePointEquiv R M.group.X (R ⧸ I)
  have he (y : M.integralSections) (a : AffineCoordinateRing R M.group.X) :
      E (f (e y)) a = Ideal.Quotient.mk I (M.integralCoordinateAlgHom y a) := by
    change affineSchemePointEquiv R M.group.X (R ⧸ I)
        ((rationalPointEquiv R M.group.X y).changeRing (Algebra.ofId R (R ⧸ I))) a = _
    rw [affineSchemePointEquiv_changeRing]
    rfl
  change f (e x) = 1 ↔ _
  have h1 : f (e 1) = 1 := by rw [map_one, map_one]
  rw [← h1, ← E.injective.eq_iff]
  constructor
  · intro h a
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← he, ← he, h]
  · intro h
    apply AlgPoint.ext
    intro a
    rw [he, he, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact h a

omit [IsLocalRing R] in
private theorem pow_mod_succ (I : Ideal R) {p n : ℕ} (hp : (p : R) ∈ I) (hn : 0 < n)
    (x : M.integralSections)
    (hx : ∀ a, M.integralCoordinateAlgHom x a - M.integralCoordinateAlgHom 1 a ∈ I ^ n) :
    ∀ a, M.integralCoordinateAlgHom (x ^ p) a - M.integralCoordinateAlgHom 1 a ∈ I ^ (n+1) := by
  let φ : (R ⧸ I ^ (n+1)) →ₐ[R] (R ⧸ I ^ n) :=
    Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.le_succ n))
  have hsq : RingHom.ker φ ^ 2 = ⊥ := by
    apply le_antisymm _ bot_le
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have ha' : a ∈ I ^ n := Ideal.Quotient.eq_zero_iff_mem.mp ha
    have hb' : b ∈ I ^ n := Ideal.Quotient.eq_zero_iff_mem.mp hb
    rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.pow_le_pow_right (show n+1 ≤ n+n by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul ha' hb'
  have hkill : ∀ a ∈ RingHom.ker φ, (p : R ⧸ I ^ (n+1)) * a = 0 := by
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have ha' : a ∈ I ^ n := Ideal.Quotient.eq_zero_iff_mem.mp ha
    rw [← map_natCast (Ideal.Quotient.mk _) p, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_succ']
    exact Ideal.mul_mem_mul hp ha'
  rw [← section_mod_iff, map_pow, map_pow]
  apply Lie.affineKernel_pow_eq_one M.group φ hsq p hkill
  rw [← Lie.affineMap_comp]
  exact (M.section_mod_iff (I ^ n) x).mpr hx

private theorem kernel_pow_congruence [IsBezout R] {p : ℕ} (hp : (p : R) ∈ maximalIdeal R)
    (x : M.integralSections) (hx : M.reduction x = 1) :
    ∃ d ∈ maximalIdeal R, ∀ (n : ℕ) a,
      d ^ (n+1) ∣ M.integralCoordinateAlgHom (x ^ (p ^ n)) a - M.integralCoordinateAlgHom 1 a := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R (AffineCoordinateRing R M.group.X)).out
  let diff := fun a => M.integralCoordinateAlgHom x a - M.integralCoordinateAlgHom 1 a
  let t := insert (p : R) (s.image diff)
  let I := Ideal.span (t : Set R)
  have hx' : M.reductionAt 1 x = M.reductionAt 1 1 := by
    apply M.congruenceResiduePointsEquiv.injective
    rw [congruenceResiduePointsEquiv_reductionAt, congruenceResiduePointsEquiv_reductionAt, hx, map_one]
  have hsub : I ≤ maximalIdeal R := by
    apply Ideal.span_le.mpr
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    change M.integralCoordinateAlgHom x a - M.integralCoordinateAlgHom 1 a ∈ maximalIdeal R
    simpa only [PNat.val_ofNat, pow_one] using
      (M.reductionAt_eq_iff_integralCoordinates 1 x 1).mp hx' a
  have hpi : (p : R) ∈ I := Ideal.subset_span (Finset.mem_insert_self _ _)
  obtain ⟨d, hd : I = Ideal.span {d}⟩ := IsBezout.isPrincipal_of_FG I ⟨t, rfl⟩
  refine ⟨d, hsub (by rw [hd]; exact Ideal.subset_span (Set.mem_singleton _)), ?_⟩
  simp only [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hd]
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, pow_one, zero_add]
    have heq : (Ideal.Quotient.mkₐ R I).comp (M.integralCoordinateAlgHom x) =
        (Ideal.Quotient.mkₐ R I).comp (M.integralCoordinateAlgHom 1) := by
      apply AlgHom.ext_of_adjoin_eq_top hs
      intro a ha
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      exact Ideal.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem diff ha))
    exact fun a => (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (AlgHom.congr_fun heq a)
  | succ n ih =>
    rw [pow_succ p, pow_mul]
    exact M.pow_mod_succ I hpi (Nat.succ_pos n) _ ih

end Algebra

section Spectral

variable {O K : Type u} [CommRing O] [IsDomain O] [NontriviallyNormedField K]
  [Algebra O K] [IsFractionRing O K] [IsLocalRing O]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel O K G)

local instance powerModelAffine : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom

variable [IsAffine G.X.left]

local instance kernelGenericTopology : TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X

private theorem kernel_pow_tendsto [IsBezout O] [TopologicalSpace O] [IsTopologicalRing O]
    (hsub : Topology.IsInducing (algebraMap O K))
    (hint : ∀ b : O, ‖algebraMap O K b‖ ≤ 1)
    (hsmall : ∀ b ∈ maximalIdeal O, ‖algebraMap O K b‖ < 1)
    {p : ℕ} (hp : (p : O) ∈ maximalIdeal O)
    (x : M.integralSections) (hx : M.reduction x = 1) :
    Tendsto (fun n : ℕ => M.integralPointMap (x ^ (p ^ n))) atTop (𝓝 1) := by
  let : TopologicalSpace M.integralSections := rationalPointTopology O M.group.X
  obtain ⟨d, hd, hdiv⟩ := M.kernel_pow_congruence hp x hx
  have hd' := hsmall d hd
  have ht : Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (𝓝 1) := by
    let Φ := (rationalPointHomeomorph O M.group.X).trans (affineSchemePointHomeomorph O M.group.X O)
    apply Φ.isInducing.tendsto_nhds_iff.mpr
    rw [AlgPoint.isEmbedding_evaluation.isInducing.tendsto_nhds_iff]
    apply tendsto_pi_nhds.mpr
    intro a
    change Tendsto (fun n => M.integralCoordinateAlgHom (x ^ (p ^ n)) a) atTop
      (𝓝 (M.integralCoordinateAlgHom 1 a))
    apply hsub.tendsto_nhds_iff.mpr
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hd')
    simp only [Function.comp_apply, ← map_sub]
    obtain ⟨b, hb⟩ := hdiv n a
    rw [hb, map_mul, map_pow, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (hint b)).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hd'.le (Nat.le_succ n))
  simpa only [Function.comp_def, map_one] using
    ((M.continuous_integralPointMap hsub.continuous).tendsto 1).comp ht

private theorem eventually_reduction_eq_one
    (hsmall : ∀ b : O, ‖algebraMap O K b‖ < 1 → b ∈ maximalIdeal O)
    {z : ℕ → M.integralSections}
    (hz : Tendsto (fun n => M.integralPointMap (z n)) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, M.reduction (z n) = 1 := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType O (AffineCoordinateRing O M.group.X)).out
  have he (x : M.integralSections) (a : AffineCoordinateRing O M.group.X) :
      M.coordinateAlgHom (M.integralPointMap x) a = algebraMap O K (M.integralCoordinateAlgHom x a) := by
    unfold coordinateAlgHom
    rw [genericModelPointEquiv_integralPointMap, affineSchemePointEquiv_changeRing]
    rfl
  have h (a : AffineCoordinateRing O M.group.X) : ∀ᶠ n in atTop,
      M.integralCoordinateAlgHom (z n) a - M.integralCoordinateAlgHom 1 a ∈ maximalIdeal O := by
    have ha := ((M.continuous_coordinateAlgHom_apply_generic a).tendsto 1).comp hz
    have hb : Tendsto (fun n => algebraMap O K (M.integralCoordinateAlgHom (z n) a)) atTop
        (𝓝 (algebraMap O K (M.integralCoordinateAlgHom 1 a))) := by
      simpa only [Function.comp_def, ← he, map_one] using ha
    filter_upwards [Metric.tendsto_nhds.mp hb 1 zero_lt_one] with n hn
    apply hsmall
    rw [map_sub, ← dist_eq_norm]
    exact hn
  have hh : ∀ᶠ n in atTop, ∀ a ∈ s,
      M.integralCoordinateAlgHom (z n) a - M.integralCoordinateAlgHom 1 a ∈ maximalIdeal O :=
    (eventually_all_finset s).mpr fun a _ => h a
  filter_upwards [hh] with n hn
  have h1 : M.reductionAt 1 (z n) = M.reductionAt 1 1 := by
    apply (M.reductionAt_eq_iff_of_adjoin_eq_top hs _ _ _).mpr
    intro a ha
    simpa only [PNat.val_ofNat, pow_one] using hn a ha
  rw [← M.congruenceResiduePointsEquiv_reductionAt, h1, map_one, map_one]

private theorem kernel_pow_map [IsBezout O] [TopologicalSpace O] [IsTopologicalRing O]
    (hsub : Topology.IsInducing (algebraMap O K))
    (hint : ∀ b : O, ‖algebraMap O K b‖ ≤ 1)
    (hsmall : ∀ b : O, b ∈ maximalIdeal O ↔ ‖algebraMap O K b‖ < 1)
    {p : ℕ} (hp : (p : O) ∈ maximalIdeal O)
    (f : rationalPoints G →* rationalPoints G) (hf : Continuous f)
    (x y : M.integralSections) (he : f (M.integralPointMap x) = M.integralPointMap y)
    (hx : M.reduction x = 1) : ∃ n : ℕ, M.reduction y ^ (p ^ n) = 1 := by
  have ht := (hf.tendsto 1).comp (M.kernel_pow_tendsto hsub hint (fun b => (hsmall b).mp) hp x hx)
  have hty : Tendsto (fun n : ℕ => M.integralPointMap (y ^ (p ^ n))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, map_pow, he, map_one] using ht
  obtain ⟨n, hn⟩ := (M.eventually_reduction_eq_one (fun b => (hsmall b).mpr) hty).exists
  exact ⟨n, by rw [← map_pow]; exact hn⟩

end Spectral
end Langlands.GroupScheme.IntegralModel

namespace Langlands.Endoscopy.Weighted.Facet

open Langlands.GroupScheme LocalGalois.Separable Ngo Nonstandard
open scoped GeometricLie RationalLie

universe i x y r

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
section Galois
variable (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Galois action followed by inner conjugation on sections of the generic base change. -/
def galoisConjSections (σ : Gal(K/F)) (a : GeometricLie.Points K G) :
    rationalPoints (extG G) →* rationalPoints (extG G) :=
  (sectionsEquiv G).toMonoidHom.comp ((MulAut.conj a).toMonoidHom.comp
    ((Lie.affineMap G σ.toAlgHom).comp (sectionsEquiv G).symm.toMonoidHom))

private theorem sections_eq_baseChange (z : rationalPoints (extG G)) :
    (sectionsEquiv G).symm z = GaloisPointComparison.baseChangeCoeffEquiv F K G z := by
  apply Over.OverMorphism.ext
  change (Lie.affineBaseChangeEquiv F K G K
    (AffineWeil.sectionsCoeffEquiv K (extG G) z)).left =
    (GaloisPointComparison.baseChangeCoeffEquiv F K G z).left
  rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left,
    GaloisPointComparison.baseChangeCoeffEquiv_left]

variable [IsAffine G.X.left]

local instance spectralNormed : NontriviallyNormedField K := sepClosureNormedField F
local instance extTopology : TopologicalSpace (rationalPoints (extG G)) :=
  rationalPointTopology K (extG G).X

private theorem continuous_galois_field (σ : Gal(K/F)) : Continuous σ := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro b c
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (spectralNorm_eq_of_equiv σ (b-c)).symm

private theorem continuous_conj_action {L : Type u} [Field L] [Algebra F L]
    [TopologicalSpace L] [IsTopologicalRing L]
    (σ : Gal(L/F)) (hc : Continuous σ) (a : GeometricLie.Points L G)
    (e : rationalPoints (GaloisPointComparison.baseChanged F L G) ≃* GeometricLie.Points L G)
    (he : e = GaloisPointComparison.baseChangeCoeffEquiv F L G) :
    letI : TopologicalSpace (rationalPoints (GaloisPointComparison.baseChanged F L G)) :=
      rationalPointTopology L (GaloisPointComparison.baseChanged F L G).X
    Continuous fun z => e.symm (a * (σ • e z) * a⁻¹) := by
  let : TopologicalSpace (GeometricLie.Points L G) := G.affinePointsTopologicalSpace _
  let : IsTopologicalGroup (GeometricLie.Points L G) := G.affinePointsIsTopologicalGroup _
  let : TopologicalSpace (rationalPoints (GaloisPointComparison.baseChanged F L G)) :=
    rationalPointTopology L (GaloisPointComparison.baseChanged F L G).X
  let E := GaloisPointComparison.baseChangeCoeffContinuousMulEquiv F L G
  have hc' : Continuous (fun z : GeometricLie.Points L G => σ • z) :=
    G.continuous_affinePointMap (CommAlgCat.ofHom σ.toAlgHom) hc
  subst e
  exact E.symm.continuous.comp ((continuous_const.mul (hc'.comp E.continuous)).mul continuous_const)

theorem continuous_galoisConjSections (σ : Gal(K/F)) (a : GeometricLie.Points K G) :
    Continuous (galoisConjSections G σ a) :=
  continuous_conj_action G σ (continuous_galois_field σ) a (sectionsEquiv G).symm
    (MulEquiv.ext (sections_eq_baseChange G))

end Galois

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P} {S : SplitChart R k}

/-- A conjugated Galois translate of a section of trivial reduction, if integral,
has reduction killed by a power of the residue characteristic. -/
theorem Chart.OriginModel.reduce_pow_eq_one_of_conj_galois (M : C.OriginModel S)
    (σ : Gal(K/F)) (a : GeometricLie.Points K C.G) (x y : M.model.integralSections)
    (hy : (sectionsEquiv C.G).symm (M.model.integralPointMap y) =
      a * (σ • (sectionsEquiv C.G).symm (M.model.integralPointMap x)) * a⁻¹)
    (hx : M.reduce x = 1) : ∃ n : ℕ, M.reduce y ^ (ringChar k ^ n) = 1 := by
  let : NontriviallyNormedField K := sepClosureNormedField F
  let : IsAffine (extG C.G).X.left := by
    change IsAffine (Limits.pullback C.G.X.hom (algebraBaseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints (extG C.G)) := rationalPointTopology K (extG C.G).X
  have hp : (ringChar k : sepClosureIntegers F) ∈ maximalIdeal (sepClosureIntegers F) := by
    apply (residue_eq_zero_iff _).mp
    apply B.extensionIntegersResidue.injective
    rw [map_zero, map_natCast, map_natCast]
    exact CharP.cast_eq_zero _ (ringChar k)
  have hx' : M.model.reduction x = 1 := (MulEquiv.map_eq_one_iff M.special).mp hx
  let f := galoisConjSections C.G σ a
  have hf : Continuous f := continuous_galoisConjSections C.G σ a
  have he : f (M.model.integralPointMap x) = M.model.integralPointMap y :=
    (sectionsEquiv C.G).toEquiv.eq_symm_apply.mp hy.symm
  have hm (b : sepClosureIntegers F) : b ∈ maximalIdeal (sepClosureIntegers F) ↔
      ‖algebraMap (sepClosureIntegers F) K b‖ < 1 := by
    rw [Valuation.mem_maximalIdeal_iff (v := sepClosureValuation F)]
    exact NNReal.coe_lt_coe.symm
  have hi (b : sepClosureIntegers F) : ‖algebraMap (sepClosureIntegers F) K b‖ ≤ 1 :=
    NNReal.coe_le_coe.mpr b.property
  obtain ⟨n, hn⟩ := M.model.kernel_pow_map Topology.IsInducing.subtypeVal hi hm hp f hf x y he hx'
  refine ⟨n, ?_⟩
  change M.special (M.model.reduction y) ^ (ringChar k ^ n) = 1
  rw [← map_pow, hn, map_one]

end Langlands.Endoscopy.Weighted.Facet
