import Langlands.Covering.KazhdanPatterson.KPAdelicIntertwiningChamberSmoothness
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueFiniteEquivariance
import Langlands.Covering.KazhdanPatterson.KPIntertwiningContinuationLevel
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteSlices
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatInversionComparison
import Langlands.Global.Arithmetic.PrescriptionLocalPowerIndex

/-! # Smooth values of compact-finite adelic intertwining continuations -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight NumberField
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

open Langlands.Analysis.Meromorphic
open Langlands.Global.RankinSelbergGlobal.GaugeDescent
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open scoped Manifold

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "p∞" => MonoidHom.comp
  (ContinuousMonoidHom.toMonoidHom (AdelicGL.infinite K r)) p
local notation "pf" => MonoidHom.comp
  (ContinuousMonoidHom.toMonoidHom (AdelicGL.finite K r)) p
local notation "C" => infiniteCompactPreimage p

private theorem infiniteCompactPreimage_finite_eq_one (k : C) : pf k.val = 1 := by
  obtain ⟨x, _, hx⟩ := k.property
  change AdelicGL.ofInfinite K r x = p k.val at hx
  change AdelicGL.finite K r (p k.val) = 1
  rw [← hx, AdelicGL.finite_ofInfinite]

private theorem infiniteCompactPreimage_mem_standardCompact (k : C) :
    p k.val ∈ standardCompact K r := by
  obtain ⟨x, hx, hp⟩ := k.property
  change AdelicGL.ofInfinite K r x = p k.val at hp
  rw [← hp, mem_standardCompact_iff, AdelicGL.infinite_ofInfinite, AdelicGL.finite_ofInfinite]
  exact ⟨hx, (FiniteAdelicGL.standardIntegral K r).one_mem⟩

private theorem exists_mul_of_adelicProjection (g : E) :
    ∃ a b : E, g = a * b ∧ pf a = 1 ∧ p∞ b = 1 := by
  obtain ⟨a, ha⟩ := kpNumberFieldAdelicProjection_surjective D
    (AdelicGL.ofInfinite K r (AdelicGL.infinite K r (p g)))
  refine ⟨a, a⁻¹ * g, (mul_inv_cancel_left _ _).symm, ?_, ?_⟩
  · change AdelicGL.finite K r (p a) = 1
    rw [ha, AdelicGL.finite_ofInfinite]
  · rw [map_mul, map_inv]
    change (AdelicGL.infinite K r (p a))⁻¹ * AdelicGL.infinite K r (p g) = 1
    rw [ha, AdelicGL.infinite_ofInfinite, inv_mul_cancel]

private theorem infiniteDiagonal_eq_idelicDiagonal (d : Fin r → (InfiniteAdeles K)ˣ) :
    AdelicGL.ofInfinite K r (diagonalMatrixUnits (InfiniteAdeles K) d) =
      diagonalMatrixUnits (Adeles K) (fun i => infiniteIdelesInclusion K (d i)) := by
  apply Units.ext
  ext i j
  by_cases hij : i = j
  · subst j
    change ((diagonalMatrixUnits (InfiniteAdeles K) d) i i, (1 : FiniteAdelicGL K r) i i) =
      (diagonalMatrixUnits (Adeles K) (fun k => infiniteIdelesInclusion K (d k))) i i
    change ((diagonalMatrixUnits (InfiniteAdeles K) d).val i i,
      (1 : Matrix (Fin r) (Fin r) (FiniteAdeles K)) i i) = _
    rw [diagonalMatrixUnits_val, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]
    rfl
  · change ((diagonalMatrixUnits (InfiniteAdeles K) d) i j, (1 : FiniteAdelicGL K r) i j) =
      (diagonalMatrixUnits (Adeles K) (fun k => infiniteIdelesInclusion K (d k))) i j
    change ((diagonalMatrixUnits (InfiniteAdeles K) d).val i j,
      (1 : Matrix (Fin r) (Fin r) (FiniteAdeles K)) i j) = _
    rw [diagonalMatrixUnits_val, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [diagonalMatrixUnits_val, Matrix.diagonal_apply_ne _ hij]
    rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ

set_option maxHeartbeats 800000 in
/-- Infinite Iwasawa decomposition modulo the power centre reduces the
archimedean arguments to finitely many compact translates. -/
private theorem exists_infiniteSliceRepresentatives (ω : kpPowerCenterPreimage D c →* ℂˣ) :
    ∃ (m : ℕ) (t : Fin m → E), ∀ a : E, pf a = 1 →
      ∃ (j : Fin m) (k : C) (s : ℂˣ),
        ∀ F ∈ S ω, ∀ b : E, F (a * b) = (s : ℂ) * F (t j * (k.val * b)) := by
  classical
  let := D.adelicTopology
  let X := Fin r → (InfiniteAdeles K)ˣ
  let P := (powMonoidHom (α := X) n).range
  let : P.FiniteIndex := finiteIndex_power_range_pi _ n
    (fun _ => infiniteAdeles_power_finiteIndex K n (NeZero.ne n))
  let : Finite (X ⧸ P) := Subgroup.finite_quotient_of_finiteIndex
  let e := Finite.equivFin (X ⧸ P)
  let d : X →* AdelicGL K r := (AdelicGL.ofInfinite K r).toMonoidHom.comp
    (diagonalMatrixUnits (InfiniteAdeles K))
  choose t ht using fun j : Fin (Nat.card (X ⧸ P)) =>
    kpNumberFieldAdelicProjection_surjective D (d (e.symm j).out)
  refine ⟨_, t, fun a ha => ?_⟩
  obtain ⟨β, κ, hβκ, hβ, hκ⟩ := exists_infinite_iwasawa K r (p∞ a)
  let B : upperTriangularSubgroup r (InfiniteAdeles K) := ⟨β, hβ⟩
  let v := triangularUnipotent B
  let δ : X := triangularDiagonal r (InfiniteAdeles K) B
  let q : X ⧸ P := QuotientGroup.mk δ
  have hq : δ / q.out ∈ P := QuotientGroup.eq_iff_div_mem.mp (QuotientGroup.out_eq' q).symm
  obtain ⟨z, hz⟩ := hq
  change z ^ n = δ / q.out at hz
  have hδ : δ = z ^ n * q.out := by rw [hz, div_mul_cancel]
  have hv : AdelicGL.ofInfinite K r v.val ∈ upperUnipotent r (Adeles K) := by
    constructor
    · intro i j hij
      change (v.val i j, (1 : FiniteAdelicGL K r) i j) = (0, 0)
      exact Prod.ext (UpperUnipotent.entry_eq_zero v hij) (Matrix.one_apply_ne (ne_of_gt hij))
    · intro i
      change (v.val i i, (1 : FiniteAdelicGL K r) i i) = (1, 1)
      exact Prod.ext (UpperUnipotent.entry_diag v i) (Matrix.one_apply_eq i)
  let u : upperUnipotent r (Adeles K) := ⟨_, hv⟩
  let hcent := kpNumberFieldAdelicProjection_ker_le_center D
  let hpow := kpNumberFieldAdelicProjection_ker_pow_eq_one D hA
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let L := borelUnipotentSplitting hcent hpow (NeZero.pos n) hsurj
  have hL : IsCompatibleBorelLift U L.val :=
    isCompatibleBorelLift_splitting U (NeZero.pos n) hcent hpow hsurj
  obtain ⟨m, hm⟩ := hsurj (d (z ^ n))
  have hmZ : m ∈ kpPowerCenterPreimage D c := by
    change p m ∈ kpPowerCenterImage K r n c
    rw [hm, show d (z ^ n) = AdelicGL.ofInfinite K r
      (diagonalMatrixUnits (InfiniteAdeles K) (z ^ n)) from rfl, infiniteDiagonal_eq_idelicDiagonal]
    refine ⟨_, pi_mem_scalarPiSubgroup (fun i => ⟨infiniteIdelesInclusion K (z i), ?_⟩), rfl⟩
    exact (map_pow (infiniteIdelesInclusion K) (z i) n).symm
  let j := e q
  have htj : p (t j) = d q.out := by simpa only [j, e.symm_apply_apply] using ht j
  let k := (L.val u * m * t j)⁻¹ * a
  have haProj : p a = AdelicGL.ofInfinite K r (p∞ a) := by
    exact AdelicGL.ext_infinite_finite K r (AdelicGL.infinite_ofInfinite K r _).symm
      (ha.trans (AdelicGL.finite_ofInfinite K r _).symm)
  have hkp : p k = AdelicGL.ofInfinite K r κ := by
    change p ((L.val u * m * t j)⁻¹ * a) = _
    rw [map_mul, map_inv, map_mul, map_mul, L.property, hm, htj, mul_assoc,
      ← d.map_mul, ← hδ, haProj, hβκ, map_mul]
    change (AdelicGL.ofInfinite K r v.val * AdelicGL.ofInfinite K r
      (diagonalMatrixUnits (InfiniteAdeles K) δ))⁻¹ * _ = _
    rw [← map_mul, triangularUnipotent_mul_diagonal B, inv_mul_cancel_left]
  have hkmem : k ∈ C := ⟨κ, hκ, hkp.symm⟩
  refine ⟨j, ⟨k, hkmem⟩, ω ⟨m, hmZ⟩ *
    borelHalfModulus p ⟨m, kpPowerCenterPreimage_le_borelPreimage D c hmZ⟩, ?_⟩
  intro F hF b
  have hind := (mem_borelInducedFunctions p U _ _ ω F).mp (Submodule.mem_inf.mp hF).1
  have hu := invariant_borelLift_of_block U L.val hL F hind.2.2.2.2 u
  have hak : a = L.val u * m * t j * k := (mul_inv_cancel_left _ _).symm
  rw [hak, mul_assoc (L.val u * m * t j), mul_assoc (L.val u * m), mul_assoc (L.val u), hu,
    hind.2.2.2.1 ⟨m, hmZ⟩]
  rfl

variable (μ : @Measure (Adeles K) (borel (Adeles K)))

local notation "N" => kpNormalizedIntertwining D hOpen hπ hA σ hσ μ

set_option maxHeartbeats 800000 in
/-- The linear relations in the source compact orbit hold in the target
compact orbit throughout the inversion convergence domain. -/
private theorem exists_compactTranslateExpansion (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : E → ℂ} (hf : f ∈ S ω) (hfin : IsInfiniteCompactFinite p f)
    (w : Equiv.Perm (Fin r)) :
    ∃ (m : ℕ) (k₀ : Fin m → C), ∀ k : C, ∃ d : Fin m → ℂ,
      ∀ ν ∈ kpIntertwiningInversionConvergenceSet w l, ∀ g : E,
        N w (flatBorelFamily p f ν) ν (g * k.val) =
          ∑ i, d i * N w (flatBorelFamily p f ν) ν (g * (k₀ i).val) := by
  classical
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  let T (k : C) (x : E) := f (x * k.val)
  let B := Submodule.span ℂ (Set.range T)
  let : FiniteDimensional ℂ B := hfin
  let T' (k : C) : B := ⟨T k, Submodule.subset_span (Set.mem_range_self k)⟩
  obtain ⟨ι, a, _, hspan, hli⟩ := exists_linearIndependent' ℂ T'
  let : Finite ι := hli.finite_of_isNoetherian
  let e := Finite.equivFin ι
  let k₀ (i : Fin (Nat.card ι)) := a (e.symm i)
  refine ⟨_, k₀, fun k => ?_⟩
  have hmem : T' k ∈ Submodule.span ℂ (Set.range fun i => T' (k₀ i)) := by
    change T' k ∈ Submodule.span ℂ (Set.range ((T' ∘ a) ∘ e.symm))
    rw [e.symm.surjective.range_comp, hspan]
    exact Submodule.subset_span (Set.mem_range_self k)
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have he (x : E) : T k x = ∑ i, d i * T (k₀ i) x := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum,
      Submodule.coe_smul] using (congrArg (fun F : B => F.val x) hd).symm
  refine ⟨d, fun ν hν g => ?_⟩
  have hflat : flatBorelFamily p (T k) ν =
      fun x => ∑ i, d i * flatBorelFamily p (T (k₀ i)) ν x := by
    funext x
    rw [flatBorelFamily, he, Finset.mul_sum]
    simp only [flatBorelFamily]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hbound := kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hω hl hf
  have hint (i : Fin (Nat.card ι)) :
      Integrable (borelIntertwiningIntegrand U w (flatBorelFamily p (T (k₀ i)) ν) g)
        (Measure.pi fun _ => μ) := by
    rw [show T (k₀ i) = (fun x => f (x * (k₀ i).val)) from rfl,
      flatBorelFamily_comp_right_of_mem_standardCompact p ν f
        (infiniteCompactPreimage_mem_standardCompact D (k₀ i))]
    have harg : borelIntertwiningIntegrand U w
        (fun x => flatBorelFamily p f ν (x * (k₀ i).val)) g =
        borelIntertwiningIntegrand U w (flatBorelFamily p f ν) (g * (k₀ i).val) := by
      funext Y
      unfold borelIntertwiningIntegrand
      exact congrArg (flatBorelFamily p f ν) (mul_assoc _ g _)
    rw [harg]
    exact integrable_borelIntertwiningIntegrand_flatBorelFamily_of_inversions D hOpen hπ hA σ hσ
      μ hμ hf.1.1 hbound w (g * (k₀ i).val) hν
  have hEq (f' : E → ℂ) (x : E) :
      borelFlatIntertwiningInCompactPicture U μ w ν f' x = N w (flatBorelFamily p f' ν) ν x := by
    obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p x)
    rw [borelFlatIntertwiningInCompactPicture_eq U μ w ν f' ht,
      borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w _ ν ht]
    change (borelHeightCharacter (ν ∘ w.symm) t)⁻¹ *
      (borelHeightCharacter (ν ∘ w.symm) t * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ (borelHeightCharacter_ne_zero _ _), one_mul]
  have hcomp (k' : C) : N w (flatBorelFamily p f ν) ν (g * k'.val) =
      borelFlatIntertwiningInCompactPicture U μ w ν (T k') g := by
    rw [← hEq]
    exact (borelFlatIntertwiningInCompactPicture_comp_right_of_mem_standardCompact U μ w ν f g
      (infiniteCompactPreimage_mem_standardCompact D k')).symm
  simp only [hcomp, borelFlatIntertwiningInCompactPicture]
  rw [hflat, borelIntertwiningIntegral_finset_sum U μ w Finset.univ d _ (fun i _ => hint i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The continuation of a compact-finite section through scalar meromorphic
matrix values takes values in the conjugate smooth inducing space on the common domain. -/
def KPIntertwiningContinuationSmoothValuesStatement : Prop :=
  ∀ [Finite A], 0 < r → IsCovolumeOneAdeleHaar μ →
  ∀ {ε : A →* ℂˣ} {ω ω' : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ},
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ w : Equiv.Perm (Fin r),
      IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω' →
      ∀ {f : E → ℂ}, f ∈ S ω → IsInfiniteCompactFinite p f →
        ∀ {M : (Fin r → ℂ) → E → ℂ} {Δ : Set (Fin r → ℂ)},
          (letI := D.adelicTopology
           IsKPIntertwiningContinuation p (borelIntertwiningIntegral U μ w) w f M) →
          (∀ g, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν g) Δ) →
          ∀ ν ∈ Δ, M ν ∈ S ω'

set_option maxHeartbeats 1200000 in
theorem kpIntertwiningContinuationSmoothValues :
    KPIntertwiningContinuationSmoothValuesStatement D c hOpen hπ hA σ hσ μ := by
  classical
  let := D.adelicTopology
  intro _ hr hμ ε ω ω' l hω hl w hω' f hf hfin M Δ hM hmer
  let W := kpEisensteinConvergenceSet l ∩ Δ
  have hWo : IsOpen W := (isOpen_kpEisensteinConvergenceSet l).inter (hmer 1).1
  have hWne : W.Nonempty := (hmer 1).2.1.inter_open_nonempty _
    (isOpen_kpEisensteinConvergenceSet l)
    ((isOpen_kpEisensteinConvergenceSet_inter_regular l 0).2.mono Set.inter_subset_left)
  have hchamber {ν : Fin r → ℂ} (hν : ν ∈ W) :
      N w (flatBorelFamily p f ν) ν = M ν :=
    kpNormalizedIntertwining_eq_of_isKPIntertwiningContinuation_of_mem D c hOpen hπ hA σ hσ μ
      hμ hω hl hf (isFlatBorelFamily_flatBorelFamily p f) w hM hmer hν.1 hν.2
  let V := Submodule.span ℂ (M '' W)
  have hV : V ≤ S ω' := Submodule.span_le.mpr (by
    rintro _ ⟨ν, hν, rfl⟩
    rw [← hchamber hν]
    exact kpNormalizedIntertwining_mem_kpEisensteinSections_of_inversions D c hOpen hπ hA σ hσ μ
      hμ hω hl w hω' hf ν (kpEisensteinConvergenceSet_subset_inversionConvergence w l hν.1))
  let J : Subgroup E :=
    { carrier := {k | ∀ ν ∈ Δ, ∀ g : E, M ν (g * k) = M ν g}
      one_mem' := fun ν _ g => by rw [mul_one]
      mul_mem' := fun {x y} hx hy ν hν g => by rw [← mul_assoc, hy ν hν, hx ν hν]
      inv_mem' := fun {x} hx ν hν g => by simpa only [mul_assoc, inv_mul_cancel, mul_one] using
        (hx ν hν (g * x⁻¹)).symm }
  have hJ : ∀ᶠ k in 𝓝 (1 : E), p∞ k = 1 → k ∈ J :=
    hM.hasUniformFiniteLevel hmer (kpNumberFieldAdelicProjection_continuous D hOpen hπ) hf.1.2.2.1
  have hfix (F : V) (x : J) (g : E) : F.val (g * x.val) = F.val g := by
    let L := (LinearMap.proj (g * x.val) : (E → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj g
    have hL : V ≤ L.ker := Submodule.span_le.mpr (by
      rintro _ ⟨ν, hν, rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (x.property ν hν.2 g)))
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hL F.property))
  let R := kpFiniteSliceRepresentatives D hOpen hπ c σ hσ hr hA ω' J hJ
  obtain ⟨m, t, ht⟩ := exists_infiniteSliceRepresentatives D c hOpen hπ hA σ hσ ω'
  obtain ⟨d, k₀, hk₀⟩ := exists_compactTranslateExpansion D c hOpen hπ hA σ hσ μ hμ hω hl hf hfin w
  let I := Fin m × R.val × Fin d
  let test (i : I) := t i.1 * i.2.1.val * (k₀ i.2.2).val
  let ev : V →ₗ[ℂ] (I → ℂ) := (LinearMap.funLeft ℂ ℂ test).comp V.subtype
  have hker : LinearMap.ker ev = ⊥ := by
    rw [eq_bot_iff]
    intro F hF
    have htest (i : I) : F.val (test i) = 0 := congrFun (LinearMap.mem_ker.mp hF) i
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext g
    change F.val g = 0
    obtain ⟨a, b, hab, ha, hb⟩ := exists_mul_of_adelicProjection D g
    obtain ⟨y, hy, s, hs⟩ := R.property.2 b hb
    obtain ⟨j, k, v, hv⟩ := ht a ha
    obtain ⟨coeff, hcoeff⟩ := hk₀ k
    let L : (E → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (t j * y * k.val) -
      ∑ i, coeff i • LinearMap.proj (test (j, ⟨y, hy⟩, i))
    have hL : V ≤ L.ker := Submodule.span_le.mpr (by
      rintro _ ⟨ν, hν, rfl⟩
      apply LinearMap.mem_ker.mpr
      simp only [L, test, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, sub_eq_zero]
      rw [← hchamber hν]
      exact hcoeff ν (kpEisensteinConvergenceSet_subset_inversionConvergence w l hν.1) (t j * y))
    have hzero : F.val (t j * y * k.val) = 0 := by
      have he := LinearMap.mem_ker.mp (hL F.property)
      simp only [L, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, htest, mul_zero, Finset.sum_const_zero, sub_zero] at he
      exact he
    rw [hab, hs F.val (hV F.property) (hfix F) a ha, hv F.val (hV F.property) y,
      (kpCommute_archimedean_finite D k.val y (infiniteCompactPreimage_finite_eq_one D k)
        (R.property.1 y hy)).eq, ← mul_assoc (t j) y k.val, hzero, mul_zero, mul_zero]
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective ev hker
  let b (i : I) : E → ℂ := (ψ (Pi.basisFun ℂ I i)).val
  let H (ν : Fin r → ℂ) : E → ℂ := ∑ i, M ν (test i) • b i
  have hH (ν : Fin r → ℂ) : H ν ∈ S ω' :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hV (ψ (Pi.basisFun ℂ I i)).property))
  have heq (ν : Fin r → ℂ) (hν : ν ∈ W) : H ν = M ν := by
    let F : V := ⟨M ν, Submodule.subset_span ⟨ν, hν, rfl⟩⟩
    have hrepr : ∑ i, M ν (test i) • Pi.basisFun ℂ I i = ev F := by
      simpa only [Pi.basisFun_repr, ev, LinearMap.comp_apply, LinearMap.funLeft_apply,
        Submodule.subtype_apply, F] using (Pi.basisFun ℂ I).sum_repr (ev F)
    have hleft : ψ (ev F) = F := by
      change (ψ ∘ₗ ev) F = F
      rw [hψ]
      rfl
    have hsum : (∑ i, M ν (test i) • ψ (Pi.basisFun ℂ I i)) = F := by
      calc
        _ = ψ (∑ i, M ν (test i) • Pi.basisFun ℂ I i) := by
          rw [map_sum]
          simp only [map_smul]
        _ = F := by rw [hrepr, hleft]
    simpa only [H, b, Submodule.coe_sum, Submodule.coe_smul] using
      congrArg (fun x : V => x.val) hsum
  have hmerH (g : E) : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => H ν g) Δ := by
    have h (i : I) : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => M ν (test i) * b i g) Δ := by
      have hconst : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
          (fun _ : Fin r → ℂ => b i g) Set.univ := isMeromorphicOn_const _
      have hmul := (hmer (test i)).mul hconst
      rw [Set.inter_univ] at hmul
      exact hmul
    have hHeval : (fun ν => H ν g) = ∑ i, (fun ν => M ν (test i) * b i g) := by
      funext ν
      simp only [H, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hHeval]
    exact IsMeromorphicOn.sum Finset.univ (hmer g).1 (hmer g).2.1 (fun i _ => h i)
  intro ν hν
  have hMH : M ν = H ν := by
    funext g
    exact (hmer g).eqOn_of_eqOn_open (hmerH g) hWo hWne
      (fun z hz => (congrFun (heq z hz.1) g).symm) ⟨hν, hν⟩
  rw [hMH]
  exact hH ν

end Langlands.KazhdanPatterson
