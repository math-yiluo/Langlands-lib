import Langlands.Stabilization.Local.Schwartz.Rationality
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.HarmonicAnalysis.TorusFourierInversion
import Langlands.HarmonicAnalysis.TorusFourierSynthesis

/-! # Proof of the Schwartz property and rationality of an orbital class given by a recursion -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Schwartz

open Spectral HarmonicAnalysis Endoscopy.SimultaneousTransfer

universe u v w t r

section Algebra

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

theorem monomial_mem_regular (x : Λ) : monomial x ∈ regular Λ :=
  Algebra.subset_adjoin ⟨x, rfl⟩

theorem const_mem_regular (c : ℂ) : (fun _ : Torus Λ => c) ∈ regular Λ :=
  (regular Λ).algebraMap_mem c

theorem denominator_cons (p : ↥Λ × ℂ) (L : List (↥Λ × ℂ)) (z : Torus Λ) :
    denominator (p :: L) z = (monomial p.1 z - p.2) * denominator L z := by
  simp [denominator]

theorem denominator_append (L L' : List (↥Λ × ℂ)) (z : Torus Λ) :
    denominator (L ++ L') z = denominator L z * denominator L' z := by
  simp [denominator, List.map_append, List.prod_append]

theorem denominator_mem_regular (L : List (↥Λ × ℂ)) : denominator L ∈ regular Λ := by
  induction L with
  | nil =>
    have h : denominator ([] : List (↥Λ × ℂ)) = 1 := by
      funext z; simp [denominator]
    rw [h]
    exact (regular Λ).one_mem
  | cons p L ih =>
    have h : denominator (p :: L) = (monomial p.1 - fun _ => p.2) * denominator L := by
      funext z; simp [denominator_cons]
    rw [h]
    exact (regular Λ).mul_mem
      ((regular Λ).sub_mem (monomial_mem_regular _) (const_mem_regular _)) ih

variable {κ : Type u} {coroot : κ → V}

theorem onCorootRays_append {L L' : List (↥Λ × ℂ)} (h : OnCorootRays coroot L)
    (h' : OnCorootRays coroot L') : OnCorootRays coroot (L ++ L') := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h p hp
  · exact h' p hp

theorem isCorootRational_zero : IsCorootRational (Λ := Λ) coroot 0 :=
  ⟨[], fun p hp => by simp at hp, 0, (regular Λ).zero_mem, fun z _ => by simp⟩

/-- Coroot rationality is preserved by `F + c • G`: the denominator of the
concatenated list is the product of the two denominators. -/
theorem isCorootRational_add_smul {F G : Torus Λ → ℂ} (hF : IsCorootRational coroot F)
    (hG : IsCorootRational coroot G) (c : ℂ) : IsCorootRational coroot (F + c • G) := by
  obtain ⟨L, hL, g, hg, hFg⟩ := hF
  obtain ⟨L', hL', g', hg', hGg⟩ := hG
  refine ⟨L ++ L', onCorootRays_append hL hL',
    g * denominator L' + c • (g' * denominator L), ?_, ?_⟩
  · exact (regular Λ).add_mem ((regular Λ).mul_mem hg (denominator_mem_regular L'))
      ((regular Λ).smul_mem ((regular Λ).mul_mem hg' (denominator_mem_regular L)) c)
  · intro z hz
    rw [denominator_append] at hz ⊢
    have h1 : denominator L z ≠ 0 := left_ne_zero_of_mul hz
    have h2 : denominator L' z ≠ 0 := right_ne_zero_of_mul hz
    have e1 := hFg z h1
    have e2 := hGg z h2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [← e1, ← e2]
    ring

theorem isCorootRational_sub {F G : Torus Λ → ℂ} (hF : IsCorootRational coroot F)
    (hG : IsCorootRational coroot G) : IsCorootRational coroot (F - G) := by
  have h := isCorootRational_add_smul hF hG (-1)
  have e : F + (-1 : ℂ) • G = F - G := by
    funext z; simp [sub_eq_add_neg]
  rwa [e] at h

theorem isCorootRational_add {F G : Torus Λ → ℂ} (hF : IsCorootRational coroot F)
    (hG : IsCorootRational coroot G) : IsCorootRational coroot (F + G) := by
  have h := isCorootRational_add_smul hF hG 1
  rwa [one_smul] at h

theorem isCorootRational_sum {ι : Type*} (s : Finset ι) {F : ι → Torus Λ → ℂ}
    (hF : ∀ i ∈ s, IsCorootRational coroot (F i)) :
    IsCorootRational coroot (∑ i ∈ s, F i) :=
  Finset.sum_induction F (IsCorootRational coroot) (fun _ _ => isCorootRational_add)
    isCorootRational_zero hF

theorem rapidlyDecreasing_zero : RapidlyDecreasing (0 : Λ → ℂ) :=
  fun _ _ => ⟨0, fun x => by simp⟩

theorem RapidlyDecreasing.add {c c' : Λ → ℂ} (hc : RapidlyDecreasing c)
    (hc' : RapidlyDecreasing c') : RapidlyDecreasing (c + c') := by
  intro l N
  obtain ⟨C, hC⟩ := hc l N
  obtain ⟨C', hC'⟩ := hc' l N
  refine ⟨C + C', fun x => ?_⟩
  have hn : ‖(c + c') x‖ ≤ ‖c x‖ + ‖c' x‖ := norm_add_le _ _
  have hp : 0 ≤ |l x| ^ N := pow_nonneg (abs_nonneg _) N
  calc |l x| ^ N * ‖(c + c') x‖ ≤ |l x| ^ N * (‖c x‖ + ‖c' x‖) :=
        mul_le_mul_of_nonneg_left hn hp
    _ = |l x| ^ N * ‖c x‖ + |l x| ^ N * ‖c' x‖ := by ring
    _ ≤ C + C' := add_le_add (hC x) (hC' x)

theorem RapidlyDecreasing.neg {c : Λ → ℂ} (hc : RapidlyDecreasing c) :
    RapidlyDecreasing (-c) := by
  intro l N
  obtain ⟨C, hC⟩ := hc l N
  exact ⟨C, fun x => by simpa using hC x⟩

theorem RapidlyDecreasing.sub {c c' : Λ → ℂ} (hc : RapidlyDecreasing c)
    (hc' : RapidlyDecreasing c') : RapidlyDecreasing (c - c') := by
  rw [sub_eq_add_neg]
  exact hc.add hc'.neg

theorem rapidlyDecreasing_sum {ι : Type*} (s : Finset ι) {c : ι → Λ → ℂ}
    (hc : ∀ i ∈ s, RapidlyDecreasing (c i)) : RapidlyDecreasing (∑ i ∈ s, c i) :=
  Finset.sum_induction c RapidlyDecreasing (fun _ _ ha hb => ha.add hb)
    rapidlyDecreasing_zero hc

theorem imaginaryRestriction_sub (F G : Torus Λ → ℂ) :
    imaginaryRestriction (F - G) = imaginaryRestriction F - imaginaryRestriction G := rfl

theorem imaginaryRestriction_sum {ι : Type*} (s : Finset ι) (F : ι → Torus Λ → ℂ) :
    imaginaryRestriction (∑ i ∈ s, F i) = ∑ i ∈ s, imaginaryRestriction (F i) := by
  funext μ
  simp [imaginaryRestriction, Finset.sum_apply]

/-- The Fourier series is linear on coefficient families whose series converge. -/
theorem series_sub_sum {c : Λ → ℂ} {ι : Type*} (s : Finset ι) {d : ι → Λ → ℂ}
    (hc : ∀ t, Summable fun x => phase x t * c x)
    (hd : ∀ i ∈ s, ∀ t, Summable fun x => phase x t * d i x) :
    series (c - ∑ i ∈ s, d i) = series c - ∑ i ∈ s, series (d i) := by
  funext t
  have hs : Summable fun x => ∑ i ∈ s, phase x t * d i x :=
    summable_sum fun i hi => hd i hi t
  simp only [series, Pi.sub_apply, Finset.sum_apply]
  rw [← Summable.tsum_finsetSum fun i hi => hd i hi t, ← (hc t).tsum_sub hs]
  congr 1
  funext x
  rw [mul_sub, Finset.mul_sum]

end Algebra

section Coefficients

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M]

omit [Module ℝ V] in
theorem classCoefficient_sub_sum {D : HeightChart M Λ} {ι : Type w} (O : OrbitalChart D ι)
    (T : O.compact.Q →ₗ[ℂ] ℂ) (p : O.almost.Q) {n : ℕ} (q : Fin n → O.almost.Q) :
    classCoefficient O T (p - ∑ j, q j) =
      classCoefficient O T p - ∑ j, classCoefficient O T (q j) := by
  funext X
  simp [classCoefficient, map_sub, map_sum, Finset.sum_apply]

end Coefficients


section Coordinates

open Langlands.Plancherel Langlands.HarmonicAnalysis.TorusFourier
open scoped ComplexConjugate Real

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- The vector with integer coordinates `m` in the basis `b`. -/
def latticeVector (b : Module.Basis (Fin n) ℝ V) (m : Fin n → ℤ) : V :=
  ∑ i, (m i : ℝ) • b i

theorem repr_latticeVector (b : Module.Basis (Fin n) ℝ V) (m : Fin n → ℤ) (i : Fin n) :
    b.repr (latticeVector b m) i = m i := by
  rw [latticeVector, b.repr_sum_self]

variable {Λ : AddSubgroup V} {b : Module.Basis (Fin n) ℝ V}

theorem mem_iff_exists_int (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ) (v : V) :
    v ∈ Λ ↔ ∀ i, ∃ k : ℤ, (k : ℝ) = b.repr v i := by
  rw [← hb, Submodule.mem_toAddSubgroup, b.mem_span_iff_repr_mem ℤ]
  simp only [Set.mem_range, algebraMap_int_eq, eq_intCast]

/-- The integer coordinates of a lattice vector in a basis spanning the lattice. -/
def latticeCoord (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ) (x : Λ)
    (i : Fin n) : ℤ :=
  Classical.choose ((mem_iff_exists_int hb x).1 x.2 i)

theorem latticeCoord_spec (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ) (x : Λ)
    (i : Fin n) : (latticeCoord hb x i : ℝ) = b.repr x i :=
  Classical.choose_spec ((mem_iff_exists_int hb x).1 x.2 i)

theorem latticeVector_mem (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ)
    (m : Fin n → ℤ) : latticeVector b m ∈ Λ :=
  (mem_iff_exists_int hb _).2 fun i => ⟨m i, (repr_latticeVector b m i).symm⟩

/-- A basis of `V` spanning `Λ` over `ℤ` identifies `Λ` with `ℤⁿ`. -/
def latticeEquiv (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ) :
    (Fin n → ℤ) ≃ Λ where
  toFun m := ⟨latticeVector b m, latticeVector_mem hb m⟩
  invFun := latticeCoord hb
  left_inv m := by
    funext i
    have h := latticeCoord_spec hb ⟨latticeVector b m, latticeVector_mem hb m⟩ i
    rw [Subtype.coe_mk, repr_latticeVector] at h
    exact_mod_cast h
  right_inv x := by
    apply Subtype.ext
    change ∑ i, ((latticeCoord hb x i : ℤ) : ℝ) • b i = (x : V)
    simp_rw [latticeCoord_spec hb x]
    exact b.sum_repr (x : V)

theorem latticeEquiv_coe (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ)
    (m : Fin n → ℤ) : ((latticeEquiv hb m : Λ) : V) = latticeVector b m := rfl

theorem apply_latticeEquiv (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ)
    (l : V →ₗ[ℝ] ℝ) (m : Fin n → ℤ) :
    l (latticeEquiv hb m : V) = ∑ i, (m i : ℝ) * l (b i) := by
  rw [latticeEquiv_coe, latticeVector, map_sum]
  simp [map_smul, smul_eq_mul]

theorem coord_latticeEquiv (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ)
    (m : Fin n → ℤ) (i : Fin n) : b.coord i (latticeEquiv hb m : V) = m i := by
  rw [Module.Basis.coord_apply, latticeEquiv_coe, repr_latticeVector]

theorem coord_eq_latticeCoord (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ)
    (x : Λ) (i : Fin n) : b.coord i (x : V) = latticeCoord hb x i := by
  rw [Module.Basis.coord_apply, latticeCoord_spec]

variable (Λ b) in
/-- The point of the imaginary torus with coordinates `θ` in the dual basis of `b`. -/
def torusPoint (θ : Fin n → ℝ) : RealTorus Λ :=
  QuotientAddGroup.mk (∑ i, θ i • b.coord i)

theorem torusPoint_out (t : RealTorus Λ) : torusPoint Λ b (fun i => t.out (b i)) = t := by
  rw [torusPoint, b.sum_dual_apply_smul_coord]
  exact QuotientAddGroup.out_eq' t

theorem phase_torusPoint (x : Λ) (θ : Fin n → ℝ) :
    phase x (torusPoint Λ b θ) =
      Complex.exp ((∑ i, θ i * b.coord i (x : V) : ℝ) * Complex.I) := by
  rw [torusPoint, phase_mk]
  simp [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem torusPoint_add_period (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ)
    (θ : Fin n → ℝ) (k : Fin n → ℤ) :
    torusPoint Λ b (fun i => θ i + k i * (2 * π)) = torusPoint Λ b θ := by
  rw [torusPoint, torusPoint, QuotientAddGroup.eq_iff_sub_mem]
  intro x
  refine ⟨∑ i, k i * latticeCoord hb x i, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    coord_eq_latticeCoord hb]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

variable (Λ b) in
/-- A function on the imaginary torus as a function on the coordinate torus `(S¹)ⁿ`. -/
def torusPullback (F : RealTorus Λ → ℂ) (w : Fin n → Circle) : ℂ :=
  F (torusPoint Λ b fun j => Complex.arg (w j))

theorem torusPullback_finiteTorusExp (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ)
    (F : RealTorus Λ → ℂ) (θ : Fin n → ℝ) :
    torusPullback Λ b F (finiteTorusExp θ) = F (torusPoint Λ b θ) := by
  have h : ∀ j, ∃ m : ℤ, Complex.arg ((finiteTorusExp θ) j : ℂ) = θ j + m * (2 * π) :=
    fun j => Circle.exp_eq_exp.1 (Circle.exp_arg ((finiteTorusExp θ) j))
  choose m hm using h
  unfold torusPullback
  rw [show (fun j => Complex.arg ((finiteTorusExp θ) j : ℂ)) = fun j => θ j + m j * (2 * π)
    from funext hm, torusPoint_add_period hb]

theorem isSmooth_torusPullback (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ)
    {F : RealTorus Λ → ℂ} (hF : TorusSmooth F) :
    IsSmoothFiniteTorusFunction (torusPullback Λ b F) := by
  unfold IsSmoothFiniteTorusFunction
  have e : torusPullback Λ b F ∘ finiteTorusExp =
      fun θ : Fin n → ℝ => F (QuotientAddGroup.mk (∑ i, θ i • b.coord i)) := by
    funext θ
    exact torusPullback_finiteTorusExp hb F θ
  rw [e]
  exact hF n fun i => b.coord i

theorem conj_torusCharacter_finiteTorusExp
    (hb : (Submodule.span ℤ (Set.range b)).toAddSubgroup = Λ) (m : Fin n → ℤ) (θ : Fin n → ℝ) :
    conj (torusCharacter m (finiteTorusExp θ)) =
      phase (latticeEquiv hb (-m)) (torusPoint Λ b θ) := by
  rw [torusCharacter_finiteTorusExp, angleForm_apply, phase_torusPoint, ← Complex.exp_conj]
  simp_rw [coord_latticeEquiv hb]
  congr 1
  have hs : (∑ i, θ i * (((-m) i : ℤ) : ℝ)) = -(∑ j, (m j : ℝ) * θ j) := by
    simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm (θ i) _
  rw [hs, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem norm_phase (x : Λ) (t : RealTorus Λ) : ‖phase x t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_mul_phase_neg (y x : Λ) (t : RealTorus Λ) :
    phase y t * phase (-x) t = phase (y - x) t := by
  simp only [phase, AddSubgroup.coe_sub, AddSubgroup.coe_neg, map_sub, map_neg]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end Coordinates

section Fourier

open Langlands.Plancherel Langlands.HarmonicAnalysis.TorusFourier
open scoped ComplexConjugate

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- Clause 1 of `FourierSeriesStatement`, summability: for rapidly decreasing coefficients the
Fourier series converges absolutely at every point of the imaginary torus. -/
theorem summable_phase_mul (hΛ : FullLattice Λ) {c : Λ → ℂ} (hc : RapidlyDecreasing c)
    (t : RealTorus Λ) : Summable fun x => phase x t * c x := by
  obtain ⟨n, b, hb⟩ := hΛ
  set e := latticeEquiv hb
  refine Summable.of_norm ?_
  simp_rw [norm_mul, norm_phase, one_mul]
  rw [← e.summable_iff]
  obtain ⟨C₀, hC₀⟩ := hc 0 0
  choose C hC using fun j => hc (b.coord j) (2 * n)
  set B : ℝ := 2 ^ (2 * n) * (|C₀| + ∑ j, |C j|)
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
    ((summable_prod_one_add_abs_sq_inv (J := Fin n)).mul_left B)
  have hP : 0 < ∏ j, (1 + |(m j : ℝ)|) ^ 2 :=
    Finset.prod_pos fun j _ => by positivity
  have hprod : ∏ j, (1 + |(m j : ℝ)|) ^ 2 ≤ (1 + ‖m‖) ^ (2 * n) := by
    calc ∏ j, (1 + |(m j : ℝ)|) ^ 2 ≤ ∏ _j : Fin n, (1 + ‖m‖) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
          have h : |(m j : ℝ)| ≤ ‖m‖ := by
            simpa only [Int.norm_eq_abs] using norm_le_pi_norm m j
          gcongr
      _ = (1 + ‖m‖) ^ (2 * n) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hcoef : (1 + ∑ j, |(m j : ℝ)| ^ (2 * n)) * ‖c (e m)‖ ≤ |C₀| + ∑ j, |C j| := by
    rw [add_mul, one_mul, Finset.sum_mul]
    have h0 : ‖c (e m)‖ ≤ |C₀| := by
      have := hC₀ (e m)
      simp only [LinearMap.zero_apply, abs_zero, pow_zero, one_mul] at this
      exact this.trans (le_abs_self _)
    refine add_le_add h0 (Finset.sum_le_sum fun j _ => ?_)
    have := hC j (e m)
    rw [coord_latticeEquiv hb] at this
    exact this.trans (le_abs_self _)
  have hmain : (∏ j, (1 + |(m j : ℝ)|) ^ 2) * ‖c (e m)‖ ≤ B := by
    calc (∏ j, (1 + |(m j : ℝ)|) ^ 2) * ‖c (e m)‖ ≤ (1 + ‖m‖) ^ (2 * n) * ‖c (e m)‖ := by
          gcongr
      _ ≤ 2 ^ (2 * n) * (1 + ∑ j, |(m j : ℝ)| ^ (2 * n)) * ‖c (e m)‖ := by
          gcongr
          exact one_add_norm_pow_le m (2 * n)
      _ = 2 ^ (2 * n) * ((1 + ∑ j, |(m j : ℝ)| ^ (2 * n)) * ‖c (e m)‖) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left hcoef (by positivity)
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rw [le_div_iff₀ hP, mul_comm]
  exact hmain

/-- Clause 2 of `FourierSeriesStatement`: a smooth function on the imaginary torus has rapidly
decreasing Fourier coefficients and is the sum of its Fourier series. -/
theorem torusCoefficient_of_torusSmooth (hΛ : FullLattice Λ) (σ : Measure (RealTorus Λ))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] {F : RealTorus Λ → ℂ} (hF : TorusSmooth F) :
    RapidlyDecreasing (torusCoefficient σ F) ∧ series (torusCoefficient σ F) = F := by
  obtain ⟨n, b, hb⟩ := id hΛ
  let K : TopologicalSpace.PositiveCompacts (Fin n → Circle) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure (Fin n → Circle) := Measure.haarMeasure K
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  set f := torusPullback Λ b F
  have hf : IsSmoothFiniteTorusFunction f := isSmooth_torusPullback hb hF
  have hfz : ∀ θ, f (finiteTorusExp θ) = F (torusPoint Λ b θ) := torusPullback_finiteTorusExp hb F
  set a := torusFourierCoeff μ f
  have hsum : Summable fun m => ‖a m‖ := summable_norm_torusFourierCoeff μ hf
  have hinv : ∀ z, HasSum (fun m => a m * conj (torusCharacter m z)) (f z) :=
    hasSum_torusFourierCoeff_mul_conj_of_isProbabilityMeasure μ hf.continuous hsum
  set e := latticeEquiv hb
  have : Countable Λ := e.symm.injective.countable
  set g : Λ ≃ (Fin n → ℤ) := e.symm.trans (Equiv.neg _)
  set c : Λ → ℂ := fun x => a (-(e.symm x))
  have hg : ∀ x, g x = -(e.symm x) := fun x => rfl
  have hFsum : ∀ t, HasSum (fun x => phase x t * c x) (F t) := by
    intro t
    have ht : torusPoint Λ b (fun i => t.out (b i)) = t := torusPoint_out t
    have h1 := hinv (finiteTorusExp fun i => t.out (b i))
    rw [hfz, ht] at h1
    simp_rw [conj_torusCharacter_finiteTorusExp hb, ht] at h1
    have h2 := (g.hasSum_iff).2 h1
    convert h2 using 1
    funext x
    simp only [Function.comp_apply, hg, neg_neg, c]
    rw [show (latticeEquiv hb) (e.symm x) = x from e.apply_symm_apply x, mul_comm]
  have hsumc : Summable fun x => ‖c x‖ := by
    exact ((g.summable_iff).2 hsum).congr fun x => by simp only [Function.comp_apply, hg, c]
  have hseries : series c = F := funext fun t => (hFsum t).tsum_eq
  have hcoef : torusCoefficient σ F = c := by
    funext x
    unfold torusCoefficient
    have hint : ∀ y : Λ, Integrable (fun t => phase y t * c y * phase (-x) t) σ := by
      intro y
      refine Integrable.of_bound
        (((phase_continuous y).mul continuous_const).mul
          (phase_continuous (-x))).aestronglyMeasurable ‖c y‖
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, norm_mul, norm_phase, norm_phase, one_mul, mul_one]
    have hnorm : ∀ y : Λ, ∫ t, ‖phase y t * c y * phase (-x) t‖ ∂σ = ‖c y‖ := by
      intro y
      simp only [norm_mul, norm_phase, one_mul, mul_one]
      simp
    calc ∫ t, F t * phase (-x) t ∂σ = ∫ t, ∑' y, phase y t * c y * phase (-x) t ∂σ := by
          congr 1
          funext t
          rw [← (hFsum t).tsum_eq, tsum_mul_right]
      _ = ∑' y, ∫ t, phase y t * c y * phase (-x) t ∂σ :=
          (integral_tsum_of_summable_integral_norm hint (by simpa only [hnorm] using hsumc)).symm
      _ = ∑' y, c y * (if y - x = 0 then 1 else 0) := by
          congr 1
          funext y
          have : (fun t => phase y t * c y * phase (-x) t) = fun t => c y * phase (y - x) t := by
            funext t
            rw [← phase_mul_phase_neg]
            ring
          rw [this, integral_const_mul, integral_phase hΛ σ]
      _ = c x := by
          rw [tsum_eq_single x fun y hy => by simp [sub_eq_zero, hy]]
          simp
  have hdec : RapidlyDecreasing c := by
    intro l N
    obtain ⟨M₀, hM₀⟩ := exists_norm_le_of_isSmooth hf
    choose Mj hMj using fun j =>
      exists_norm_le_of_isSmooth (isSmoothFiniteTorusFunction_iterate_torusPartialDeriv hf j N)
    set M : ℝ := |M₀| + ∑ j, |Mj j|
    have hsM : 0 ≤ ∑ j, |Mj j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hB := one_add_norm_pow_mul_norm_torusFourierCoeff_le μ hf N (M := M)
      (fun z => (hM₀ z).trans ((le_abs_self _).trans (le_add_of_nonneg_right hsM)))
      (fun j z => (hMj j z).trans ((le_abs_self _).trans
        ((Finset.single_le_sum (f := fun i => |Mj i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ j)).trans (le_add_of_nonneg_left (abs_nonneg _)))))
    set K : ℝ := ∑ i, |l (b i)|
    refine ⟨K ^ N * (2 ^ N * (1 + Fintype.card (Fin n)) * (M * μ.real Set.univ)), fun x => ?_⟩
    obtain ⟨m, rfl⟩ := e.surjective x
    have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hl : |l (e m : V)| ≤ K * ‖-m‖ := by
      rw [apply_latticeEquiv hb, norm_neg, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, mul_comm]
      have h : |(m i : ℝ)| ≤ ‖m‖ := by
        simpa only [Int.norm_eq_abs] using norm_le_pi_norm m i
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    simp only [c, Equiv.symm_apply_apply]
    calc |l (e m : V)| ^ N * ‖a (-m)‖ ≤ (K * (1 + ‖-m‖)) ^ N * ‖a (-m)‖ := by
          gcongr
          exact hl.trans (by nlinarith [norm_nonneg (-m)])
      _ = K ^ N * ((1 + ‖-m‖) ^ N * ‖a (-m)‖) := by rw [mul_pow, mul_assoc]
      _ ≤ K ^ N * (2 ^ N * (1 + Fintype.card (Fin n)) * (M * μ.real Set.univ)) :=
          mul_le_mul_of_nonneg_left (hB (-m)) (pow_nonneg hK N)
  rw [hcoef]
  exact ⟨hdec, hseries⟩

end Fourier

section Step

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

/-- The two facts of Fourier analysis on the imaginary torus that the recursion step uses:
the series of a rapidly decreasing family converges at every point, and a smooth function
has rapidly decreasing coefficients and is the sum of its Fourier series. -/
def FourierInputs (σ : Measure (RealTorus Λ)) : Prop :=
  (∀ c : Λ → ℂ, RapidlyDecreasing c → ∀ t, Summable fun x => phase x t * c x) ∧
    ∀ F : RealTorus Λ → ℂ, TorusSmooth F →
      RapidlyDecreasing (torusCoefficient σ F) ∧ series (torusCoefficient σ F) = F

variable {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M]

/-- The recursion step for one linear form, given the Fourier inputs. -/
theorem rationalityStep_of_fourierInputs {σ : Measure (RealTorus Λ)} (hσ : FourierInputs σ)
    {D : HeightChart M Λ} {ι : Type w} (O : OrbitalChart D ι)
    {κ : Type u} (coroot : κ → V) (T : O.compact.Q →ₗ[ℂ] ℂ)
    (p : O.almost.Q) {n : ℕ} (q : Fin n → O.almost.Q)
    (hp : IsWeightedFourier σ coroot (classCoefficient O T p))
    (hq : ∀ j, RapidlyDecreasing (classCoefficient O T (q j)) ∧
      HasRationalSpectrum O coroot T (q j)) :
    RapidlyDecreasing (classCoefficient O T (p - ∑ j, q j)) ∧
      HasRationalSpectrum O coroot T (p - ∑ j, q j) := by
  obtain ⟨hsum, hsmooth⟩ := hσ
  obtain ⟨Fp, hFp, hFps, hFpc⟩ := hp
  obtain ⟨hdecp, hserp⟩ := hsmooth _ hFps
  rw [hFpc] at hdecp hserp
  choose hdecq Fq hFq hserq using hq
  rw [classCoefficient_sub_sum]
  refine ⟨hdecp.sub (rapidlyDecreasing_sum _ fun j _ => hdecq j), ?_⟩
  refine ⟨Fp - ∑ j, Fq j, isCorootRational_sub hFp (isCorootRational_sum _ fun j _ => hFq j),
    ?_⟩
  unfold classSpectralFunction
  rw [classCoefficient_sub_sum, series_sub_sum _ (hsum _ hdecp) fun j _ => hsum _ (hdecq j),
    imaginaryRestriction_sub, imaginaryRestriction_sum, hserp]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hserq j

end Step


section Assembly

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

theorem fourierInputs (hΛ : FullLattice Λ) (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure]
    [IsProbabilityMeasure σ] : FourierInputs σ :=
  ⟨fun _ hc t => summable_phase_mul hΛ hc t, fun _ hF => torusCoefficient_of_torusSmooth hΛ σ hF⟩

end Assembly

/-- Assertion (1)–(2) of VIII.1.8 for one step of the recursion and one linear form. -/
theorem rationalityStep : RationalityStepStatement.{u, v, w} := by
  intro V _ _ Λ hΛ σ _ _ M _ _ _ _ _ _ D ι O κ coroot T p n q hp hq
  exact rationalityStep_of_fourierInputs (fourierInputs hΛ σ) O coroot T p q hp hq

/-- Assertions (1) and (2) of VIII.1.8 for an extension given by the recursion. -/
theorem recursionRationality : RecursionRationalityStatement.{u, v, w, t, r} := by
  intro V _ _ Λ hΛ σ _ _ M _ _ _ _ _ _ D ι O κ coroot 𝒯 G _ _ _ _ _ _ A _ C U Φ n R hrec hΦ hR f
  have key : ∀ T ∈ 𝒯, RapidlyDecreasing (classCoefficient O T (U (C.includeTest f))) ∧
      HasRationalSpectrum O coroot T (U (C.includeTest f)) := by
    intro T hT
    rw [hrec f]
    exact rationalityStep_of_fourierInputs (fourierInputs hΛ σ) O coroot T (Φ f) (fun j => R j f)
      (hΦ f T hT) fun j => ⟨(hR f j).1 T hT, (hR f j).2 T hT⟩
  exact ⟨fun T hT => (key T hT).1, fun T hT => (key T hT).2⟩

/-- Assertions (1) and (2) of VIII.1.8 (Mœglin–Waldspurger, printed p. 952). -/
theorem rationality : RationalityStatement.{u, v, w, t, r} :=
  ⟨rationalityStep, recursionRationality⟩

end Langlands.Stabilization.Local.Schwartz
