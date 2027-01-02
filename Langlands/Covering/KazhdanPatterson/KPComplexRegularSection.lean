import Langlands.Covering.KazhdanPatterson.KPComplexSectionPullback
import Langlands.Covering.KazhdanPatterson.KPArchRegularPowerProof
import Langlands.Global.ArchimedeanPlaceSplitting
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

/-! # Smooth compact complex pullbacks over regular support -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 360000
namespace Langlands.KazhdanPatterson
open Global ArchimedeanGL KPArchRadial KPArchRadial.ComplexPlace
open BaseChange JacquetLanglands NumberField Filter
open scoped Classical _root_.Topology Manifold ContDiff Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction

variable {r n : ℕ}
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "G" => GeneralLinear r ℂ
local notation "J" => 𝓘(ℝ, M)

/-- Polynomial expression for the Weyl discriminant in a pair of matrices
that will be specialized to a group element and its inverse. -/
def kpComplexAdjointCoeff (p : M × M) : ℂ :=
  (LinearMap.charpoly ((LinearMap.mulLeft ℂ p.1).comp (LinearMap.mulRight ℂ p.2) -
    LinearMap.id)).coeff r

theorem contDiff_kpComplexAdjointCoeff : ContDiff ℝ ∞ (kpComplexAdjointCoeff (r := r)) := by
  let b := Matrix.stdBasis ℂ (Fin r) (Fin r)
  let ι := Fin r × Fin r
  let Z := fun p : M × M => LinearMap.toMatrix b b
    ((LinearMap.mulLeft ℂ p.1).comp (LinearMap.mulRight ℂ p.2) - LinearMap.id)
  have hz (i j : ι) : ContDiff ℝ ∞ fun p => Z p i j := by
    let l : M →ₗ[ℝ] ℂ := ((Finsupp.lapply i).comp b.repr.toLinearMap).restrictScalars ℝ
    have h : ContDiff ℝ ∞ fun p : M × M => p.1 * (b j * p.2) - b j :=
      (contDiff_fst.mul (contDiff_const.mul contDiff_snd)).sub contDiff_const
    simp only [Z, LinearMap.toMatrix_apply]
    exact l.toContinuousLinearMap.contDiff.comp h
  have hp (P : MvPolynomial (ι × ι) ℂ) :
      ContDiff ℝ ∞ fun p => MvPolynomial.eval (fun ij => Z p ij.1 ij.2) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
    | add P Q hP hQ => simpa only [map_add] using hP.add hQ
    | mul_X P i hP => simpa only [map_mul, MvPolynomial.eval_X] using hP.mul (hz i.1 i.2)
  let P := MvPolynomial.map (Int.castRingHom ℂ) ((Matrix.charpoly.univ ℤ ι).coeff r)
  have he : kpComplexAdjointCoeff (r := r) = fun p =>
      MvPolynomial.eval (fun ij => Z p ij.1 ij.2) P := by
    funext p
    unfold P
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, Matrix.charpoly.univ_coeff_eval₂Hom]
    change _ = (Z p).charpoly.coeff r
    unfold Z
    rw [LinearMap.charpoly_toMatrix]
    rfl
  rw [he]
  exact hp P

/-- Smoothness of the ordinary Weyl discriminant on the complex general linear group. -/
theorem contMDiff_kpComplexDiscriminant : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x : G => weylDiscriminant x) := by
  have h : ContMDiff J J ∞ (fun x : G => x.val) := Units.contMDiff_val
  have hi : ContMDiff J J ∞ (fun x : G => x⁻¹) := contMDiff_inv J ∞
  have hp : ContMDiff J 𝓘(ℝ, M × M) ∞ (fun x : G => (x.val, x⁻¹.val)) :=
    h.prodMk_space (h.comp hi)
  have hf : ContMDiff 𝓘(ℝ, M × M) 𝓘(ℝ, ℂ) ∞ (kpComplexAdjointCoeff (r := r)) :=
    contDiff_kpComplexAdjointCoeff.contMDiff
  have he : (fun x : G => weylDiscriminant x) =
      kpComplexAdjointCoeff ∘ (fun x : G => (x.val, x⁻¹.val)) := rfl
  rw [he]
  exact hf.comp hp

theorem contMDiffAt_kpComplexWeylWeight (x : G) (hx : IsRegularSemisimple x) :
    ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun y : G => (‖weylDiscriminant y‖ : ℂ)) x := by
  have h := det_ordinaryWeylDifferential x hx
  have hn : weylDiscriminant x ≠ 0 := h.2 ▸ h.1.ne_zero
  have hs : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ : ℂ)) (weylDiscriminant x) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_id.norm ℂ hn)
  exact hs.comp_contMDiffAt (contMDiff_kpComplexDiscriminant x)

private local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
  constructor
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff

private local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ := by
  constructor
  intro z hz
  rw [contMDiffAt_iff_contDiffAt]
  exact contDiffAt_inv ℝ hz

theorem contMDiffAt_kpComplexWeylRatio (x : G) (hx : IsRegularSemisimple (x ^ n)) :
    ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (kpComplexWeylRatio n) x := by
  have hpow (k : ℕ) : ContMDiffAt J J ∞ (fun y : G => y ^ k) x := by
    induction k with
    | zero => simp only [pow_zero]; exact contMDiffAt_const
    | succ k ih => simp only [pow_succ]; exact ih.mul (show ContMDiffAt J J ∞ id x from contMDiffAt_id)
  have hr := kpRegular_of_regular_pow hx
  have h := det_ordinaryWeylDifferential x hr
  have hn : weylDiscriminant x ≠ 0 := h.2 ▸ h.1.ne_zero
  exact ((contMDiffAt_kpComplexWeylWeight _ hx).comp x (hpow n)).div₀
    (contMDiffAt_kpComplexWeylWeight x hr) (by exact_mod_cast norm_ne_zero_iff.mpr hn)

variable {K : Type} [Field K] [NumberField K]
local notation "V" => NumberField.InfinitePlace K
local notation "A" => InfiniteAdelicGL K (r+1)
local notation "T" => SmoothCompactKernel K (r+1)
local notation "U" => ArchimedeanGL K (r+1)
local notation "I" => 𝓘(ℝ, ArchimedeanMatrix K (r+1))
local notation "e" => archimedeanGLCoordinates K (r+1)
local notation "ev" => infiniteCoordinates K (r+1)

/-- Every matrix in the closed support has regular semisimple components. -/
def KPArchRegularKernel (g : SmoothCompactKernel K r) : Prop :=
  ∀ z ∈ tsupport g.val.val, ∀ v, IsRegularSemisimple (infiniteCoordinates K r z v)

section Complex
variable [IsTotallyComplex K]
local notation "hv" => IsTotallyComplex.isComplex
local notation "q" => fun v : V => linearModel (hv v) (r+1)

private theorem complex_mixed_eval (v : V) (y : U) :
    (q) v (ev ((e).symm y) v) = complexPlaceGLProjection ⟨v, hv v⟩ y := by
  have hp (u : A) : (q) v (ev u v) = complexPlaceGLProjection ⟨v, hv v⟩ (e u) := rfl
  rw [hp, ContinuousMulEquiv.apply_symm_apply]

private theorem complex_mixed_regular (v : V) (y : A)
    (hy : IsRegularSemisimple (ev (y ^ n) v)) :
    IsRegularSemisimple ((q) v (ev y v) ^ n) := by
  rw [← map_pow, ← Pi.pow_apply, ← map_pow]
  let z : GeneralLinear (r+1) v.Completion := ev (y ^ n) v
  change (z.val.map
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (hv v)).toRingHom).charpoly.Separable
  rw [Matrix.charpoly_map]
  exact Polynomial.Separable.map (show z.val.charpoly.Separable from hy)

theorem KPArchRegularKernel.smooth_pullback {g : T} (hg : KPArchRegularKernel g) (n : ℕ) :
    kpComplexSectionPullback n g ∈ smoothFunctions K (r+1) := by
  intro x
  by_cases hx : (e).symm x ^ n ∈ tsupport g.val.val
  · have hp (k : ℕ) : ContMDiffAt I I ∞ (fun z : U => z ^ k) x := by
      induction k with
      | zero => simp only [pow_zero]; exact contMDiffAt_const
      | succ k ih => simp only [pow_succ]; exact ih.mul (show ContMDiffAt I I ∞ id x from contMDiffAt_id)
    have hs : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => g.val.val ((e).symm y ^ n)) x := by
      simp only [← map_pow]
      exact (g.val.property (x ^ n)).comp (f := fun z : U => z ^ n) x (hp n)
    have hw : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => ∏ v : V,
        kpComplexWeylRatio n ((q) v (ev ((e).symm y) v))) x := by
      apply ContMDiffAt.prod
      intro v _
      have hreg := complex_mixed_regular v ((e).symm x) (hg _ hx v)
      simp only [complex_mixed_eval] at hreg ⊢
      exact (contMDiffAt_kpComplexWeylRatio _ hreg).comp x (contMDiff_complexPlaceGLProjection ⟨v, hv v⟩ x)
    exact hw.mul hs
  · have hu := (((e).symm.continuous.pow n).tendsto x).eventually
      ((isClosed_tsupport g.val.val).isOpen_compl.mem_nhds hx)
    apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hu] with y hy
    change (e).symm y ^ n ∉ tsupport g.val.val at hy
    rw [kpComplexSectionPullback, image_eq_zero_of_notMem_tsupport hy, mul_zero]

/-- Compactness of roots over regular support makes the smooth pullback a test. -/
theorem KPArchRegularKernel.exists_pullback {g : T} (hg : KPArchRegularKernel g) (hn : n ≠ 0) :
    ∃ j : T, j.val.val = kpComplexSectionPullback n g := by
  have h := kpArchRegularPower K (r+1) n hn (tsupport g.val.val) g.property.isCompact hg
  refine h.2 _ (fun x hx => ?_) (fun _ _ => ⟨⟨_,hg.smooth_pullback n⟩, EventuallyEq.rfl⟩)
  rw [kpComplexSectionPullback, image_eq_zero_of_notMem_tsupport hx, mul_zero]
end Complex

namespace KPTraceCoverData
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)

/-- Pure tests with regular support at infinity have a matching section kernel. -/
theorem exists_sectionKernelPair_of_regular {g : T} (hg : KPArchPureKernel g)
    (hs : KPArchRegularKernel g) : ∃ j : T, C.SectionKernelPair hr h1 j g := by
  by_cases hn : 2 < n
  · have : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.mp
      (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hn
        ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec))
    obtain ⟨j,hj⟩ := hs.exists_pullback (NeZero.ne n)
    exact ⟨j,C.complex_sectionKernelPair hr h1 hg hj⟩
  have h2 := (h1 2 (by decide) (by omega)).1
  have hne : n ≠ 2 := fun h => (by decide : ¬ Nat.Coprime 2 2) (h ▸ h2)
  have hpos := NeZero.pos n
  obtain rfl : n = 1 := by omega
  exact ⟨g,C.degreeOne_sectionKernelPair hr h1 hg⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
