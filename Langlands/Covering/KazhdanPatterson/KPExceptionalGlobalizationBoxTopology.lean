import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationLocalBox
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusLocalTopology

/-! # Openness of box subgroups in the covered local torus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology NumberField Langlands.Global KTheory IsDedekindDomain
open scoped _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)

attribute [local instance] trivialCoefficientAction

universe u

section PowerMap

/-- Over a complete nontrivially normed field in which `m` is invertible, the `m`-th power map of
the units sends every neighbourhood of `1` to a neighbourhood of `1`. -/
theorem image_pow_mem_nhds_one_of_normed {L : Type*} [NontriviallyNormedField L] [CompleteSpace L]
    {m : ℕ} (hm : (m : L) ≠ 0) {N : Set Lˣ} (hN : N ∈ 𝓝 (1 : Lˣ)) :
    (fun x : Lˣ => x ^ m) '' N ∈ 𝓝 (1 : Lˣ) := by
  have hd : HasStrictDerivAt (fun x : L => x ^ m) ((m : L) * (1 : L) ^ (m - 1)) 1 :=
    hasStrictDerivAt_pow m 1
  have hd0 : (m : L) * (1 : L) ^ (m - 1) ≠ 0 := by simpa using hm
  have hmap := hd.map_nhds_eq hd0
  simp only [one_pow] at hmap
  have h1 : (Units.val '' N : Set L) ∈ 𝓝 (1 : L) := by
    simpa using Units.isOpenMap_val.image_mem_nhds hN
  have h2 : (fun x : L => x ^ m) '' (Units.val '' N) ∈ 𝓝 (1 : L) := by
    rw [← hmap]
    exact image_mem_map h1
  refine Filter.mem_of_superset
    (Units.continuous_val.continuousAt.preimage_mem_nhds (by simpa using h2)) ?_
  rintro u ⟨_, ⟨x, hx, rfl⟩, hxu⟩
  exact ⟨x, hx, Units.ext (by simpa using hxu)⟩

/-- If the `m`-th power map of a monoid sends neighbourhoods of `1` to neighbourhoods of `1`, so
does the `m`-th power map of its finite powers. -/
theorem image_pow_mem_nhds_one_pi {ι M : Type*} [Finite ι] [Monoid M] [TopologicalSpace M]
    {m : ℕ} (h : ∀ N ∈ 𝓝 (1 : M), (fun x : M => x ^ m) '' N ∈ 𝓝 (1 : M))
    {N : Set (ι → M)} (hN : N ∈ 𝓝 (1 : ι → M)) :
    (fun x : ι → M => x ^ m) '' N ∈ 𝓝 (1 : ι → M) := by
  rw [nhds_pi, Filter.mem_pi] at hN
  obtain ⟨I, -, t, ht, hts⟩ := hN
  refine Filter.mem_of_superset (set_pi_mem_nhds Set.finite_univ fun i _ => h _ (ht i)) ?_
  intro y hy
  choose x hx hxy using fun i => hy i (Set.mem_univ i)
  exact ⟨x, hts fun i _ => hx i, funext hxy⟩

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K

/-- The completion of a number field at a finite place has an element of norm larger than `1`. -/
theorem exists_one_lt_norm_finitePlaceCompletion (v : HeightOneSpectrum (𝓞 K)) :
    ∃ x : (HeightOneSpectrum.adicAbv K v).Completion, 1 < ‖x‖ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have ha0' : algebraMap (𝓞 K) K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha0
  have hlt : HeightOneSpectrum.adicAbv K v (algebraMap (𝓞 K) K a) < 1 :=
    (v.adicAbv_coe_lt_one_iff _ a).mpr ha
  have hpos : 0 < HeightOneSpectrum.adicAbv K v (algebraMap (𝓞 K) K a) :=
    (HeightOneSpectrum.adicAbv K v).pos ha0'
  refine ⟨(((algebraMap (𝓞 K) K a)⁻¹ : K) : (HeightOneSpectrum.adicAbv K v).Completion), ?_⟩
  rw [UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq, map_inv₀]
  exact (one_lt_inv₀ hpos).mpr hlt

/-- A nonzero natural number is nonzero in every completion of a number field. -/
theorem natCast_ne_zero_placeCompletion (v : V) {m : ℕ} (hm : m ≠ 0) : (m : F v) ≠ 0 := by
  intro h
  apply (Nat.cast_ne_zero (R := K)).mpr hm
  apply (algebraMap K (F v)).injective
  rw [map_natCast, map_zero, h]

/-- In every completion of a number field, the `m`-th power map of the units (`m ≠ 0`) sends
every neighbourhood of `1` to a neighbourhood of `1`. -/
theorem image_pow_mem_nhds_one_placeCompletion (v : V) {m : ℕ} (hm : m ≠ 0) {N : Set (F v)ˣ}
    (hN : N ∈ 𝓝 (1 : (F v)ˣ)) : (fun x : (F v)ˣ => x ^ m) '' N ∈ 𝓝 (1 : (F v)ˣ) := by
  have hm' := natCast_ne_zero_placeCompletion v hm
  obtain v | w := v
  · let Fv := (HeightOneSpectrum.adicAbv K v).Completion
    let : NontriviallyNormedField Fv :=
      { (inferInstance : NormedField Fv) with
        non_trivial := exists_one_lt_norm_finitePlaceCompletion v }
    exact image_pow_mem_nhds_one_of_normed (L := Fv) hm' hN
  · let e := InfinitePlace.Completion.extensionEmbedding w
    let : NontriviallyNormedField w.Completion :=
      { (inferInstance : NormedField w.Completion) with
        non_trivial := ⟨2, by
          rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
            e.map_zero, map_ofNat, Complex.norm_two]
          exact one_lt_two⟩ }
    exact image_pow_mem_nhds_one_of_normed (L := w.Completion) hm' hN

end PowerMap

section Diagonal

variable {L : Type*} [Field L]

local notation "dU" => GeneralLinear.Iwasawa.diagonalUnits

/-- The two diagonal embeddings of unit tuples into the general linear group agree. -/
theorem diagonalUnits_eq_diagonalMatrixUnits {r : ℕ} (θ : Fin r → Lˣ) :
    dU θ = diagonalMatrixUnits L θ :=
  Units.ext rfl

/-- The diagonal embedding of unit tuples is continuous. -/
theorem continuous_diagonalUnits [TopologicalSpace L] [IsTopologicalRing L] {r : ℕ} :
    Continuous (dU : (Fin r → Lˣ) → Matrix.GeneralLinearGroup (Fin r) L) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (Continuous.matrix_diagonal
      (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i))).congr
      fun _ => rfl
  · exact (Continuous.matrix_diagonal
      (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i))).congr
      fun _ => rfl

end Diagonal

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "dU" => GeneralLinear.Iwasawa.diagonalUnits

omit [NumberField K] [NeZero n] in
private theorem pow_two_pow_two_pow_choose_two (a : rootsOfUnity n K) :
    ((a ^ 2) ^ 2) ^ n.choose 2 = 1 := by
  have h2 : n.choose 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  have hn : a ^ n = 1 := Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have he : 2 * (2 * n.choose 2) = n * (2 * (n - 1)) := by
    calc 2 * (2 * n.choose 2) = 2 * (n.choose 2 * 2) := by ring
      _ = n * (2 * (n - 1)) := by rw [h2]; ring
  rw [← pow_mul, ← pow_mul, he, pow_mul, hn, one_pow]

variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (KTheory.placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

set_option hygiene false in
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]

include hcoeff in
/-- A box subgroup is open in the covered torus when the box contains the `2n`-th powers of a
neighbourhood of the identity and the projection is a local homeomorphism. -/
theorem isOpen_kpLocalBoxSubgroup (v : V) (B : Subgroup (Fin r → (F v)ˣ))
    (hB : IsKPPlacePairingTrivial hζ c v B)
    (hBn : ∀ᶠ θ in 𝓝 (1 : Fin r → (F v)ˣ), θ ^ (2 * n) ∈ B)
    (hπ : IsLocalHomeomorph (projection ((D₀).localCocycle v))) :
    IsOpen ((kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v B hB).subgroupOf
      (kpLocalTorusPreimage D₀ v) : Set (kpLocalTorusPreimage D₀ v)) := by
  obtain ⟨φ, hφ1, hφ⟩ := hπ 1
  have hp1 : φ 1 = 1 := by
    rw [← hφ]
    exact map_one _
  have ht1 : dU (1 : Fin r → (F v)ˣ) ∈ φ.target := by
    rw [map_one, ← hp1]
    exact φ.map_source hφ1
  have hs1 : φ.symm (dU (1 : Fin r → (F v)ˣ)) = 1 := by
    have h := φ.left_inv hφ1
    rwa [hp1, ← map_one dU] at h
  have hΨc : ContinuousAt (fun θ : Fin r → (F v)ˣ => φ.symm (dU θ) ^ (2 * n)) 1 :=
    ((φ.continuousAt_symm ht1).comp continuous_diagonalUnits.continuousAt).pow _
  have hN : dU ⁻¹' φ.target ∩ ((fun θ : Fin r → (F v)ˣ => φ.symm (dU θ) ^ (2 * n)) ⁻¹' φ.source ∩
      {θ | θ ^ (2 * n) ∈ B}) ∈ 𝓝 (1 : Fin r → (F v)ˣ) := by
    refine Filter.inter_mem ?_ (Filter.inter_mem ?_ hBn)
    · exact continuous_diagonalUnits.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds ht1)
    · refine hΨc.preimage_mem_nhds (φ.open_source.mem_nhds ?_)
      rw [hs1, one_pow]
      exact hφ1
  have h2n : 2 * n ≠ 0 := Nat.mul_ne_zero two_ne_zero (NeZero.ne n)
  have himg := image_pow_mem_nhds_one_pi
    (fun N hN => image_pow_mem_nhds_one_placeCompletion v h2n hN) hN
  have hU : {x : kpLocalTorusPreimage D₀ v | x.val ∈ φ.source} ∩
      kpLocalTorusCoordinates D₀ v ⁻¹' ((fun θ : Fin r → (F v)ˣ => θ ^ (2 * n)) ''
        (dU ⁻¹' φ.target ∩ ((fun θ : Fin r → (F v)ˣ => φ.symm (dU θ) ^ (2 * n)) ⁻¹' φ.source ∩
          {θ | θ ^ (2 * n) ∈ B}))) ∈ 𝓝 (1 : kpLocalTorusPreimage D₀ v) := by
    refine Filter.inter_mem ?_ ?_
    · exact continuous_subtype_val.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds hφ1)
    · refine (continuous_kpLocalTorusCoordinates D₀ v hπ).continuousAt.preimage_mem_nhds ?_
      rw [map_one]
      exact himg
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset hU ?_
  rintro x ⟨hxV, θ, ⟨hθt, hθV, hθB⟩, hθx⟩
  have hθx' : θ ^ (2 * n) = kpLocalTorusCoordinates D₀ v x := hθx
  have hpΨ : projection ((D₀).localCocycle v) (φ.symm (dU θ)) = dU θ := by
    rw [hφ]
    exact φ.right_inv hθt
  have hpx : projection ((D₀).localCocycle v) x.val =
      projection ((D₀).localCocycle v) (φ.symm (dU θ) ^ (2 * n)) := by
    rw [map_pow, hpΨ, ← diagonalMatrixUnits_kpLocalTorusCoordinates D₀ v x, ← hθx', map_pow,
      diagonalUnits_eq_diagonalMatrixUnits]
  have hxeq : x.val = φ.symm (dU θ) ^ (2 * n) := by
    apply φ.injOn hxV hθV
    rw [← hφ]
    exact hpx
  change x.val ∈ kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v B hB
  rw [hxeq, pow_mul]
  refine pow_mem_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff hB (θ := θ ^ 2) ?_ ?_ ?_
  · change projection ((D₀).localCocycle v) (φ.symm (dU θ) ^ 2) = dU (θ ^ 2)
    rw [map_pow, hpΨ, map_pow]
  · rw [map_pow, map_pow, MonoidHom.pow_apply]
    exact pow_two_pow_two_pow_choose_two _
  · rw [← pow_mul]
    exact hθB

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
