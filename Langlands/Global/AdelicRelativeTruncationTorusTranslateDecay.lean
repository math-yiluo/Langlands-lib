import Langlands.Global.AdelicRelativeTruncationRapidDecayStatement
import Langlands.Global.AdelicSiegelCoveringTruncationData
import Langlands.Global.ArthurSiegelPartitionProof
import Langlands.Global.ArthurSiegelCoveringProof
import Langlands.Global.AdelicPositiveTorusLogHeightBound
import Langlands.Global.ArthurTruncationCancellationProof
import Langlands.Global.AdelicRepresentationHeightPropernessProof
import Langlands.Global.AdelicCharacteristicShellUnfolding
import Langlands.Global.AdelicConstantTermAutomorphyProof

/-! # Siegel-set bounds give bounds at translates of positive torus points

Let `f` be a function on `G(𝔸)` that is left invariant under the rational points `P_0(F)` of the
minimal standard parabolic subgroup and satisfies, on every Siegel set `S^R(T_1, ω)` with the
compact subgroup `K`, the root-logarithm bound from `RelativeTruncationRapidDecayStatement`,
`|f(x)| ≤ B ‖x‖^r e^{−n ∑_{β ∈ Δ_0^R} β(H_0(x))}`. The underlying rapid-decrease property is
Arthur 2005, pp. 70–71, Proposition 13.2(a). Then `f` satisfies a bound of the same shape at
the points `a c`, where `a` runs over the positive torus `A_0` with `β(H_0(a)) ≥ τ` for
`β ∈ Δ_0^R` and `c` runs over a compact set `Ω`, with the height factor `‖a c‖^r` replaced by
`e^{r R}` for any `R` bounding `|χ(H_0(a))|` over a fixed finite rationally spanning set of
characters `χ`.

The proof uses the Siegel covering `G(𝔸) = P_0(F) S^{P_0}(T_0, ω)` (Arthur 1978, §6, p.941, for
the minimal parabolic): `a c = δ s` with `δ ∈ P_0(F)` and `s = n m a' k` in the Siegel set. Then
`f(a c) = f(s)` and `H_0(a') = H_0(s) = H_0(a) + H_0(c)`, so `s` lies in the Siegel set
`S^R(T_1, ω)` once `T_1` lies below `τ` by more than the bound of `H_0` on `Ω`, and the height of
`s` is bounded by the heights of the compact factors and of `a'`.

* `exists_norm_positiveTorusMap_mul_le`: the general statement.
* `exists_norm_relativeTruncation_positiveTorusMap_mul_le`: its application to relatively
  truncated functions `Λ^{T,R} φ` that satisfy the conclusion of
  `RelativeTruncationRapidDecayStatement`.
* `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`: the same with the threshold
  and the Siegel-set bounds supplied by `RelativeTruncationRapidDecayStatement`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces AdelicSiegelFactors PositiveRealTorus RepresentationGrowth
  Langlands.LinearAlgebra.RationalSpan

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Pts" => AdelicGroupPoints F G
local notation "H₀" => height hi hK hρ
local notation "M₀" => Standard.leviScheme i ν ∅
local notation "N₀" => Standard.unipotentScheme i ν ∅
local notation "nMap" => map F N₀ G (Standard.unipotentHom i ν ∅)
local notation "mMap" => map F M₀ G (Standard.leviHom i ν ∅)

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- A linear functional of the height `H_0` is continuous on `G(𝔸)`. -/
private theorem continuous_linear_height (f : V T →ₗ[ℝ] ℝ) :
    Continuous (fun x : Pts => f (H₀ x)) := by
  have hcm (m : RealCharacterParameter F (Standard.parabolicScheme i ν ∅)) :
      Continuous (realParameterPairing F _ m) := by
    induction m using TensorProduct.inductionOn with
    | tmul t χ =>
      exact (continuous_const.mul (continuous_dualEval F _ χ)).congr fun x =>
        (realParameterPairing_tmul F _ t χ x).symm
    | add x y hx hy => exact (hx.add hy).congr fun _ => by simp
  obtain ⟨v, hv⟩ := (isPerfPair_of_isSplitTorus hi.isSplitSubtorus.1).bijective_left.surjective f
  obtain ⟨m, hm⟩ := hρ.surjective v
  rw [← hv, ← hm]
  exact ((hcm m).comp hK.continuous_height).congr fun x =>
    (pair_toA0 hi.isSplitSubtorus.1 hρ (hK.height x) m).symm

omit [NumberField F] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
private theorem toA0_add (hT : IsSplitTorus T.toGrp)
    (a b : RealCharacterDual F (Standard.parabolicScheme i ν ∅)) :
    toA0 hT hρ (a + b) = toA0 hT hρ a + toA0 hT hρ b := by
  apply (isPerfPair_of_isSplitTorus hT).bijective_right.injective
  apply LinearMap.ext
  intro m
  obtain ⟨m, rfl⟩ := hρ.surjective m
  change pair T (restrictToTorus F i ν ∅ m) (toA0 hT hρ (a + b)) =
    pair T (restrictToTorus F i ν ∅ m) (toA0 hT hρ a + toA0 hT hρ b)
  rw [map_add, pair_toA0, pair_toA0, pair_toA0, map_add]

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- Left translation by `P_0(F)` does not change the height `H_0`. -/
theorem height_parabolicRationalImage_mul {δ : Pts}
    (hδ : δ ∈ parabolicRationalImage (Standard.parabolicHom i ν ∅)) (x : Pts) :
    H₀ (δ * x) = H₀ x := by
  obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hδ
  obtain ⟨q, hq⟩ := (mem_rationalImage_iff (Standard.parabolicHom i ν ∅) (b : Pts)).mp
    ((mem_parabolicRationalSubgroup_iff b).mp hb)
  change toA0 hi.isSplitSubtorus.1 hρ (hK.height ((b : Pts) * x)) =
    toA0 hi.isSplitSubtorus.1 hρ (hK.height x)
  rw [← hq, hK.height_rational_mul]

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- Left multiplication by a positive torus point adds its height. -/
theorem height_positiveTorusMap_mul (a : intrinsicSubgroup F T) (x : Pts) :
    H₀ (positiveTorusMap F i a * x) = H₀ (positiveTorusMap F i a) + H₀ x := by
  let q := map F T.toGrp (Standard.parabolicScheme i ν ∅) (torusToParabolic F i ν ∅)
    (a : AdelicGroupPoints F T.toGrp)
  have h : positiveTorusMap F i a = map F _ G (Standard.parabolicHom i ν ∅) q := by
    rw [positiveTorusMap_apply, ← map_comp_apply_of_hom, torusToParabolic_comp]
  have h1 := hK.height_map_mul q x
  have h2 := hK.height_map_mul q 1
  rw [mul_one, hK.height_of_mem K.one_mem, add_zero] at h2
  change toA0 hi.isSplitSubtorus.1 hρ (hK.height (positiveTorusMap F i a * x)) =
    toA0 hi.isSplitSubtorus.1 hρ (hK.height (positiveTorusMap F i a)) +
      toA0 hi.isSplitSubtorus.1 hρ (hK.height x)
  rw [h, h1, h2, toA0_add]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The power `‖x‖^r` of the source norm of a matrix representation is bounded by a power of
any exponential bound for the representation height of `x`. -/
private theorem exists_abs_adelicSourceNorm_rpow_le {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (r₀ H : ℝ) (hH : 0 ≤ H) :
    ∃ A r' : ℝ, 0 ≤ A ∧ 0 ≤ r' ∧ ∀ (x : Pts) (E : ℝ),
      (0 < N → adelicHeight F G rho x ≤ H * Real.exp E) →
        |adelicSourceNorm F G rho x ^ r₀| ≤ A * Real.exp (r' * E) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨|adelicSourceNorm F G rho 1 ^ r₀|, 0, abs_nonneg _, le_rfl, fun x E _ => ?_⟩
    have hx : adelicSourceNorm F G rho x = adelicSourceNorm F G rho 1 :=
      congrArg (AdelicMatrixHeight.sourceNorm F 0) (Subsingleton.elim _ _)
    rw [hx, zero_mul, Real.exp_zero, mul_one]
  let κ : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
  have hκ : 1 ≤ κ := one_le_pow₀ (by exact_mod_cast hN)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hsrc (x : Pts) : adelicHeight F G rho x = κ * adelicSourceNorm F G rho x :=
    adelicHeight_eq_scalar_mul_sourceNorm F G rho x
  rcases le_or_gt 0 r₀ with hr₀ | hr₀
  · refine ⟨H ^ r₀, r₀, Real.rpow_nonneg hH _, hr₀, fun x E hx => ?_⟩
    have hpos := adelicSourceNorm_pos F G rho hN x
    have hle : adelicSourceNorm F G rho x ≤ adelicHeight F G rho x := by
      rw [hsrc]
      exact le_mul_of_one_le_left hpos.le hκ
    rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    calc
      adelicSourceNorm F G rho x ^ r₀ ≤ adelicHeight F G rho x ^ r₀ :=
        Real.rpow_le_rpow hpos.le hle hr₀
      _ ≤ (H * Real.exp E) ^ r₀ := Real.rpow_le_rpow (hpos.le.trans hle) (hx hN) hr₀
      _ = H ^ r₀ * Real.exp (r₀ * E) := by
        rw [Real.mul_rpow hH (Real.exp_pos E).le, ← Real.exp_mul, mul_comm E r₀]
  · refine ⟨κ⁻¹ ^ r₀, 0, Real.rpow_nonneg (inv_nonneg.mpr hκ0.le) _, le_rfl, fun x E _ => ?_⟩
    have hpos := adelicSourceNorm_pos F G rho hN x
    have hge : κ⁻¹ ≤ adelicSourceNorm F G rho x := by
      rw [inv_le_iff_one_le_mul₀ hκ0, mul_comm, ← hsrc]
      exact one_le_adelicHeight F G rho hN x
    rw [abs_of_nonneg (Real.rpow_nonneg hpos.le _), zero_mul, Real.exp_zero, mul_one]
    exact Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hκ0) hge hr₀.le

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- The power `‖s‖^r` of the source norm at a point `s = n m a' k` of a Siegel set is bounded by
`A e^{r' R}`, where `R` bounds `|χ(H_0(a'))|` for `χ` in a finite rationally spanning set. -/
private theorem exists_abs_adelicSourceNorm_siegel_le {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (C : CompactFactors F G N₀ M₀)
    (hCK : C.compactSubgroup = K) (S : Finset (characterLattice T))
    (hS : ratSpan (S : Set (characterLattice T)) = ⊤) (r₀ : ℝ) :
    ∃ A r' : ℝ, 0 ≤ A ∧ 0 ≤ r' ∧ ∀ n ∈ C.omegaN, ∀ m ∈ C.omegaM,
      ∀ (a : intrinsicSubgroup F T), ∀ k ∈ K, ∀ R : ℝ, 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (H₀ (positiveTorusMap F i a))| ≤ R) →
        |adelicSourceNorm F G rho (nMap n * mMap m * positiveTorusMap F i a * k) ^ r₀| ≤
          A * Real.exp (r' * R) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨A, r', hA, hr', h⟩ := exists_abs_adelicSourceNorm_rpow_le rho r₀ 1 zero_le_one
    exact ⟨A, 0, hA, le_rfl, fun n _ m _ a k _ R _ _ => by
      have := h (nMap n * mMap m * positiveTorusMap F i a * k) 0 (fun h0 => absurd h0 (lt_irrefl 0))
      simpa using this⟩
  obtain ⟨C₀, r₁, hC₀, hr₁, htorus⟩ :=
    adelicPositiveTorusLogHeightBound i rho (S : Set (characterLattice T))
      hi.isSplitSubtorus.1 hS hN
  have hht := continuous_adelicHeight F G rho hN
  obtain ⟨Hn, hHn⟩ := (C.compact_omegaN.image (hht.comp (map F N₀ G _).continuous)).bddAbove
  obtain ⟨Hm, hHm⟩ := (C.compact_omegaM.image
    (hht.comp ((map F M₀ G _).continuous.comp continuous_subtype_val))).bddAbove
  obtain ⟨Hk, hHk⟩ := (C.compact_compactSubgroup.image hht).bddAbove
  let H := max Hn 1 * max Hm 1 * C₀ * max Hk 1
  have hH : 0 ≤ H := by positivity
  obtain ⟨A, r', hA, hr', h⟩ := exists_abs_adelicSourceNorm_rpow_le rho r₀ H hH
  refine ⟨A, r' * r₁, hA, mul_nonneg hr' hr₁, fun n hn m hm a k hk R hR0 hR => ?_⟩
  have hone (y : Pts) : 0 ≤ adelicHeight F G rho y :=
    zero_le_one.trans (one_le_adelicHeight F G rho hN y)
  have hn' : adelicHeight F G rho (nMap n) ≤ max Hn 1 :=
    (hHn ⟨n, hn, rfl⟩).trans (le_max_left _ _)
  have hm' : adelicHeight F G rho (mMap m) ≤ max Hm 1 :=
    (hHm ⟨m, hm, rfl⟩).trans (le_max_left _ _)
  have hk' : adelicHeight F G rho k ≤ max Hk 1 :=
    (hHk ⟨k, hCK ▸ hk, rfl⟩).trans (le_max_left _ _)
  have ha' : adelicHeight F G rho (positiveTorusMap F i a) ≤ C₀ * Real.exp (r₁ * R) := by
    rw [positiveTorusMap_apply]
    refine htorus a R hR0 fun χ hχ => ?_
    have hlog : eval T χ (H₀ (positiveTorusMap F i a)) = logNormHom F T a.val χ :=
      eval_height_positiveTorusMap hi hK hρ χ a
    rw [← hlog]
    exact hR χ hχ
  have hx : adelicHeight F G rho (nMap n * mMap m * positiveTorusMap F i a * k) ≤
      H * Real.exp (r₁ * R) := by
    calc
      _ ≤ adelicHeight F G rho (nMap n * mMap m * positiveTorusMap F i a) *
          adelicHeight F G rho k := adelicHeight_mul_le F G rho hN _ _
      _ ≤ adelicHeight F G rho (nMap n) * adelicHeight F G rho (mMap m) *
          adelicHeight F G rho (positiveTorusMap F i a) * adelicHeight F G rho k := by
        refine mul_le_mul_of_nonneg_right ?_ (hone _)
        refine (adelicHeight_mul_le F G rho hN _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (adelicHeight_mul_le F G rho hN _ _) (hone _)
      _ ≤ max Hn 1 * max Hm 1 * (C₀ * Real.exp (r₁ * R)) * max Hk 1 := by
        gcongr
        · exact hone _
        · exact hone _
        · exact hone _
      _ = H * Real.exp (r₁ * R) := by ring
  have := h _ (r₁ * R) fun _ => hx
  rwa [← mul_assoc] at this

include hG hν in
/-- **Bounds at translates of positive torus points.** Let `f` be left invariant under `P_0(F)`
and satisfy, on every Siegel set `S^R(T_1, ω)` with the compact subgroup `K`, the bounds
`|f(x)| ≤ B ‖x‖^r e^{−n ∑_{β ∈ Δ_0^R} β(H_0(x))}` as in
`RelativeTruncationRapidDecayStatement` (`Δ_0^R = SR`). Then for every compact `Ω ⊆ G(𝔸)`, every
`τ` and every finite set `S` of characters spanning `X(T) ⊗ ℚ` there is `r ≥ 0` such that for
every `n` there is `B` with
`|f(a c)| ≤ B e^{r R} e^{−n ∑_{β ∈ Δ_0^R} β(H_0(a))}` for all `a ∈ A_0`, all `R ≥ 0` with
`|χ(H_0(a))| ≤ R` for `χ ∈ S`, all `a` with `β(H_0(a)) ≥ τ` for `β ∈ Δ_0^R`, and all `c ∈ Ω`. -/
theorem exists_norm_positiveTorusMap_mul_le {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (f : Pts → ℂ) (SR : Finset (characterLattice T)) (hSR : SR ⊆ simpleFinset ν hG hi)
    (hinv : ∀ δ ∈ parabolicRationalImage (Standard.parabolicHom i ν ∅), ∀ x, f (δ * x) = f x)
    (hsieg : ∀ C : CompactFactors F G N₀ M₀, C.compactSubgroup = K → ∀ T₁ : V T,
      ∃ r : ℝ, ∀ n : ℕ, ∃ B : ℝ, ∀ x ∈ siegelSet hi hK hρ C SR T₁,
        ‖f x‖ ≤ B * adelicSourceNorm F G rho x ^ r *
          Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (H₀ x)))
    (Ω : Set Pts) (hΩ : IsCompact Ω) (τ : ℝ) (S : Finset (characterLattice T))
    (hS : ratSpan (S : Set (characterLattice T)) = ⊤) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
      (∀ χ ∈ S, |eval T χ (H₀ (positiveTorusMap F i a))| ≤ R) →
      (∀ β ∈ SR, τ ≤ eval T β (H₀ (positiveTorusMap F i a))) →
      ∀ c ∈ Ω, ‖f (positiveTorusMap F i a * c)‖ ≤
        B * Real.exp (r * R) *
          Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (H₀ (positiveTorusMap F i a))) := by
  obtain ⟨C, T₀, hCK, -, hcov⟩ := exists_siegelCovering_rationalCovering hG hi hK hρ hν
  have hcov' : ∀ S₀ : Set (characterLattice T), S₀ = ((∅ : Finset (characterLattice T)) : Set _) →
      (parabolicRationalImage (Standard.parabolicHom i ν S₀) : Set Pts) *
        siegelSet hi hK hρ C ∅ T₀ = Set.univ := by
    rintro S₀ rfl
    exact hcov ∅ (Finset.empty_mem_powerset _)
  have hcov0 := hcov' ∅ Finset.coe_empty.symm
  -- A bound for the coordinates of `H_0` on `Ω`.
  let g : Pts → ℝ := fun c => ∑ χ ∈ S ∪ SR, |eval T χ (H₀ c)|
  have hg : Continuous g :=
    continuous_finsetSum _ fun χ _ => (continuous_linear_height hi hK hρ (eval T χ)).abs
  obtain ⟨Mb, hMb⟩ := (hΩ.image hg).bddAbove
  let M := max Mb 0
  have hM : 0 ≤ M := le_max_right _ _
  have hgM (c : Pts) (hc : c ∈ Ω) : g c ≤ M := (hMb ⟨c, hc, rfl⟩).trans (le_max_left _ _)
  have hχM (c : Pts) (hc : c ∈ Ω) (χ : characterLattice T) (hχ : χ ∈ S ∪ SR) :
      |eval T χ (H₀ c)| ≤ M :=
    (Finset.single_le_sum (f := fun χ => |eval T χ (H₀ c)|) (fun _ _ => abs_nonneg _) hχ).trans
      (hgM c hc)
  have hSRM (c : Pts) (hc : c ∈ Ω) : |∑ β ∈ SR, eval T β (H₀ c)| ≤ M :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        fun _ _ _ => abs_nonneg _).trans (hgM c hc)
  -- The lower parameter of the Siegel set.
  let T₁ : V T := (-(|M - τ| + 1) : ℝ) ⊗ₜ[ℤ] ν
  have hT₁ (β : characterLattice T) (hβ : β ∈ SR) : eval T β T₁ ≤ -(|M - τ| + 1) := by
    have hβ' := (mem_simpleFinset hG hi).mp (hSR hβ)
    have h1 : (1 : ℝ) ≤ (latticePairing T β ν : ℝ) := by
      have := hβ'.1.2
      exact_mod_cast (show (1 : ℤ) ≤ latticePairing T β ν by omega)
    have h0 : 0 ≤ |M - τ| + 1 := by positivity
    simp only [T₁, eval_tmul]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  obtain ⟨r₀, hr₀⟩ := hsieg C hCK T₁
  obtain ⟨A, r', hA, hr', hAb⟩ :=
    exists_abs_adelicSourceNorm_siegel_le hi hK hρ rho C hCK S hS r₀
  refine ⟨r', hr', fun n => ?_⟩
  obtain ⟨B₀, hB₀⟩ := hr₀ n
  refine ⟨|B₀| * (A * Real.exp (r' * M)) * Real.exp (n * M), ?_⟩
  intro a R hR hSa hSRa c hc
  -- The Siegel covering for the minimal parabolic: `a c = δ s`.
  have hmem : positiveTorusMap F i a * c ∈
      (parabolicRationalImage (Standard.parabolicHom i ν ∅) : Set Pts) *
        siegelSet hi hK hρ C ∅ T₀ := by
    rw [hcov0]
    trivial
  obtain ⟨δ, hδ, s, hs, hδs⟩ := Set.mem_mul.mp hmem
  have hfs : f (positiveTorusMap F i a * c) = f s := by rw [← hδs, hinv δ hδ]
  have hHs : H₀ s = H₀ (positiveTorusMap F i a) + H₀ c := by
    rw [← height_positiveTorusMap_mul hi hK hρ, ← hδs,
      height_parabolicRationalImage_mul hi hK hρ hδ]
  obtain ⟨nn, hnn, m, hm, a', -, k, hk, hprod⟩ := (mem_siegelSet_iff hi hK hρ C ∅ T₀ s).mp hs
  have hHa' : H₀ (positiveTorusMap F i a') = H₀ s := by
    rw [← hprod]
    exact (height_siegel_product hG hi hν hK hρ nn m a' (hCK ▸ hk)).symm
  have hsSR : s ∈ siegelSet hi hK hρ C SR T₁ := by
    refine (mem_siegelSet_iff hi hK hρ C SR T₁ s).mpr
      ⟨nn, hnn, m, hm, a', fun β hβ => ?_, k, hk, hprod⟩
    rw [hHa', hHs, map_sub, map_add]
    have h1 := hSRa β hβ
    have h2 := hχM c hc β (Finset.mem_union_right _ hβ)
    have h3 := hT₁ β hβ
    have h4 := le_abs_self (M - τ)
    linarith [neg_abs_le (eval T β (H₀ c))]
  -- The height factor.
  have hR' : ∀ χ ∈ S, |eval T χ (H₀ (positiveTorusMap F i a'))| ≤ R + M := by
    intro χ hχ
    rw [hHa', hHs, map_add]
    exact (abs_add_le _ _).trans
      (add_le_add (hSa χ hχ) (hχM c hc χ (Finset.mem_union_left _ hχ)))
  have hX := hAb nn hnn m hm a' k (hCK ▸ hk) (R + M) (add_nonneg hR hM) hR'
  rw [hprod] at hX
  -- The decay factor.
  have hY : Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (H₀ s)) ≤
      Real.exp (n * M) *
        Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (H₀ (positiveTorusMap F i a))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hHs]
    simp only [map_add, Finset.sum_add_distrib]
    have h1 := neg_abs_le (∑ β ∈ SR, eval T β (H₀ c))
    have h2 := hSRM c hc
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ M + ∑ β ∈ SR, eval T β (H₀ c))]
  rw [hfs]
  calc
    ‖f s‖ ≤ B₀ * adelicSourceNorm F G rho s ^ r₀ *
        Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (H₀ s)) := hB₀ s hsSR
    _ ≤ |B₀| * |adelicSourceNorm F G rho s ^ r₀| *
        Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (H₀ s)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [← abs_mul]
      exact le_abs_self _
    _ ≤ |B₀| * (A * Real.exp (r' * (R + M))) *
        (Real.exp (n * M) *
          Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (H₀ (positiveTorusMap F i a)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hX (abs_nonneg _)) hY (Real.exp_pos _).le
        (mul_nonneg (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le))
    _ = |B₀| * (A * Real.exp (r' * M)) * Real.exp (n * M) * Real.exp (r' * R) *
        Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (H₀ (positiveTorusMap F i a))) := by
      rw [mul_add, Real.exp_add]
      ring

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- **Moderate growth at translates of positive torus points.** Let `|f(x)| ≤ C ‖x‖^{r_0}` on
`G(𝔸)`. For compact sets `Ω_1`, `Ω_2 ⊆ G(𝔸)` and a finite set `S` of characters spanning
`X(T) ⊗ ℚ` there are `B ≥ 0` and `r ≥ 0` such that `|f(c_1 a c)| ≤ B e^{r R}` for all `c_1 ∈ Ω_1`,
`c ∈ Ω_2`, `a ∈ A_0` and `R ≥ 0` with `|χ(H_0(a))| ≤ R` for `χ ∈ S`. -/
theorem exists_norm_mul_positiveTorusMap_mul_le_of_moderateGrowth {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (f : Pts → ℂ) {C r₀ : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C * adelicSourceNorm F G rho x ^ r₀)
    (Ω₁ Ω₂ : Set Pts) (hΩ₁ : IsCompact Ω₁) (hΩ₂ : IsCompact Ω₂)
    (S : Finset (characterLattice T)) (hS : ratSpan (S : Set (characterLattice T)) = ⊤) :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 ≤ r ∧ ∀ c₁ ∈ Ω₁, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
      (∀ χ ∈ S, |eval T χ (H₀ (positiveTorusMap F i a))| ≤ R) →
      ∀ c ∈ Ω₂, ‖f (c₁ * (positiveTorusMap F i a * c))‖ ≤ B * Real.exp (r * R) := by
  have hfa (x : Pts) (A E : ℝ) (h : |adelicSourceNorm F G rho x ^ r₀| ≤ A * Real.exp E) :
      ‖f x‖ ≤ |C| * A * Real.exp E := by
    calc ‖f x‖ ≤ C * adelicSourceNorm F G rho x ^ r₀ := hf x
      _ ≤ |C| * |adelicSourceNorm F G rho x ^ r₀| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ |C| * (A * Real.exp E) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = |C| * A * Real.exp E := by ring
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨A, r', hA, -, h⟩ := exists_abs_adelicSourceNorm_rpow_le rho r₀ 1 zero_le_one
    refine ⟨|C| * A, 0, mul_nonneg (abs_nonneg _) hA, le_rfl, fun c₁ _ a R _ _ c _ => ?_⟩
    have h1 := h (c₁ * (positiveTorusMap F i a * c)) 0 (fun h0 => absurd h0 (lt_irrefl 0))
    rw [mul_zero] at h1
    have h2 := hfa _ A 0 h1
    rwa [zero_mul]
  obtain ⟨C₀, r₁, hC₀, hr₁, htorus⟩ :=
    adelicPositiveTorusLogHeightBound i rho (S : Set (characterLattice T))
      hi.isSplitSubtorus.1 hS hN
  have hht := continuous_adelicHeight F G rho hN
  obtain ⟨H₁, hH₁⟩ := (hΩ₁.image hht).bddAbove
  obtain ⟨H₂, hH₂⟩ := (hΩ₂.image hht).bddAbove
  let H := max H₁ 1 * C₀ * max H₂ 1
  have hH : 0 ≤ H := by positivity
  obtain ⟨A, r', hA, hr', h⟩ := exists_abs_adelicSourceNorm_rpow_le rho r₀ H hH
  refine ⟨|C| * A, r' * r₁, mul_nonneg (abs_nonneg _) hA, mul_nonneg hr' hr₁,
    fun c₁ hc₁ a R hR0 hR c hc => ?_⟩
  have hone (y : Pts) : 0 ≤ adelicHeight F G rho y :=
    zero_le_one.trans (one_le_adelicHeight F G rho hN y)
  have h1' : adelicHeight F G rho c₁ ≤ max H₁ 1 := (hH₁ ⟨c₁, hc₁, rfl⟩).trans (le_max_left _ _)
  have h2' : adelicHeight F G rho c ≤ max H₂ 1 := (hH₂ ⟨c, hc, rfl⟩).trans (le_max_left _ _)
  have ha' : adelicHeight F G rho (positiveTorusMap F i a) ≤ C₀ * Real.exp (r₁ * R) := by
    rw [positiveTorusMap_apply]
    refine htorus a R hR0 fun χ hχ => ?_
    have hlog : eval T χ (H₀ (positiveTorusMap F i a)) = logNormHom F T a.val χ :=
      eval_height_positiveTorusMap hi hK hρ χ a
    rw [← hlog]
    exact hR χ hχ
  have hx : adelicHeight F G rho (c₁ * (positiveTorusMap F i a * c)) ≤
      H * Real.exp (r₁ * R) := by
    calc
      _ ≤ adelicHeight F G rho c₁ * adelicHeight F G rho (positiveTorusMap F i a * c) :=
        adelicHeight_mul_le F G rho hN _ _
      _ ≤ adelicHeight F G rho c₁ *
          (adelicHeight F G rho (positiveTorusMap F i a) * adelicHeight F G rho c) :=
        mul_le_mul_of_nonneg_left (adelicHeight_mul_le F G rho hN _ _) (hone _)
      _ ≤ max H₁ 1 * (C₀ * Real.exp (r₁ * R) * max H₂ 1) := by
        gcongr
        all_goals first | exact hone _ | exact mul_nonneg (hone _) (hone _)
      _ = H * Real.exp (r₁ * R) := by ring
  have h3 := hfa _ A _ (h _ (r₁ * R) fun _ => hx)
  calc ‖f (c₁ * (positiveTorusMap F i a * c))‖ ≤ |C| * A * Real.exp (r' * (r₁ * R)) := h3
    _ = |C| * A * Real.exp (r' * r₁ * R) := by rw [mul_assoc r' r₁ R]

include hG hν in
/-- **Bounds for relatively truncated functions at translates of positive torus points.** Let `φ`
be left invariant under the rational points `P_R(F)` of the standard parabolic subgroup `R`
(`Δ_0^R = SR`), and let `Λ^{T,R} φ` satisfy, on every Siegel set `S^R(T_1, ω)` with the compact
subgroup `K`, the bounds of Arthur 2005, Proposition 13.2(a) (the conclusion of
`RelativeTruncationRapidDecayStatement`). Then `Λ^{T,R} φ` satisfies the bounds of
`exists_norm_positiveTorusMap_mul_le` at the points `a c`. -/
theorem exists_norm_relativeTruncation_positiveTorusMap_mul_le (D : RelativeRootReflectionData i)
    {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (SR : Finset (characterLattice T))
    (hSR : SR ⊆ simpleFinset ν hG hi) (Tp : V T) {φ : Pts → ℂ}
    (hφ : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set (characterLattice T))),
      ∀ x, φ (r * x) = φ x)
    (hsieg : ∀ C : CompactFactors F G N₀ M₀, C.compactSubgroup = K → ∀ T₁ : V T,
      ∃ r : ℝ, ∀ n : ℕ, ∃ B : ℝ, ∀ x ∈ siegelSet hi hK hρ C SR T₁,
        ‖relativeTruncation hG hi D hK hρ SR Tp φ x‖ ≤ B * adelicSourceNorm F G rho x ^ r *
          Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (H₀ x)))
    (Ω : Set Pts) (hΩ : IsCompact Ω) (τ : ℝ) (S : Finset (characterLattice T))
    (hS : ratSpan (S : Set (characterLattice T)) = ⊤) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
      (∀ χ ∈ S, |eval T χ (H₀ (positiveTorusMap F i a))| ≤ R) →
      (∀ β ∈ SR, τ ≤ eval T β (H₀ (positiveTorusMap F i a))) →
      ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SR Tp φ (positiveTorusMap F i a * c)‖ ≤
        B * Real.exp (r * R) *
          Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (H₀ (positiveTorusMap F i a))) := by
  refine exists_norm_positiveTorusMap_mul_le hG hi hν hK hρ rho _ SR hSR ?_ hsieg Ω hΩ τ S hS
  intro δ hδ x
  obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hδ
  have hR : (SR : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    fun _ h => (mem_simpleFinset hG hi).mp (hSR h)
  have hb' : b ∈ parabolicRationalSubgroup F
      (Standard.parabolicHom i ν (SR : Set (characterLattice T))) :=
    parabolicRationalSubgroup_mono hG hi hν (Set.empty_subset _) hR hb
  have hφ' : ∀ a ∈ parabolicRationalSubgroup F
      (Standard.parabolicHom i ν (SR : Set (characterLattice T))), ∀ z, φ ((a : Pts) * z) = φ z :=
    fun a ha z => hφ _ ((mem_parabolicRationalSubgroup_iff a).mp ha) z
  exact relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hR hφ' ⟨b, hb'⟩ x

end Langlands.Global.ArthurTruncation

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces AdelicSiegelFactors PositiveRealTorus RepresentationGrowth
  Langlands.LinearAlgebra.RationalSpan Langlands.Automorphic.GroupSchemeFunctions

/-- **Rapid decay of relative truncations at translates of positive torus points.** Assume
`RelativeTruncationRapidDecayStatement` (Arthur 2005, Proposition 13.2(a), for the Levi subgroup
`M_R`). In its setting there is a threshold `c₀` such that for every standard parabolic `R`
(`Δ_0^R = SR`), every automorphic form `φ ∈ 𝒜_R`, every `T` with `c₀ < α(T)` for all simple
relative roots `α`, every compact `Ω ⊆ G(𝔸)`, every `τ` and every finite set `S` of characters
spanning `X(T) ⊗ ℚ` there is `r ≥ 0` such that for every `n` there is `B` with
`|Λ^{T,R} φ(a c)| ≤ B e^{r R} e^{−n ∑_{β ∈ Δ_0^R} β(H_0(a))}` for all `a ∈ A_0`, all `R ≥ 0` with
`|χ(H_0(a))| ≤ R` for `χ ∈ S`, all `a` with `β(H_0(a)) ≥ τ` for `β ∈ Δ_0^R`, and all `c ∈ Ω`. -/
theorem relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay
    (h : RelativeTruncationRapidDecayStatement)
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) {K : Subgroup (AdelicGroupPoints F G)}
    (hKmax : IsMaximalCompactSubgroup F G K)
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hKstd : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
    (hKpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho) :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
    ∃ c₀ : ℝ, ∀ SR : Finset (characterLattice T), SR ⊆ simpleFinset ν hG hi →
    ∀ φ : AdelicGroupPoints F G → ℂ,
      𝓕.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho (𝓕.finsetIndex SR) φ →
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
    ∀ Ω : Set (AdelicGroupPoints F G), IsCompact Ω → ∀ (τ : ℝ) (S : Finset (characterLattice T)),
      ratSpan (S : Set (characterLattice T)) = ⊤ →
    ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
      (∀ χ ∈ S, |eval T χ (height hi hK₀ hρ (positiveTorusMap F i a))| ≤ R) →
      (∀ β ∈ SR, τ ≤ eval T β (height hi hK₀ hρ (positiveTorusMap F i a))) →
      ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK₀ hρ SR Tp φ (positiveTorusMap F i a * c)‖ ≤
        B * Real.exp (r * R) *
          Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK₀ hρ (positiveTorusMap F i a))) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro 𝓕
  obtain ⟨c₀, hc₀⟩ := h F G T i ν hG hi hν D hρ K hKmax hK₀ hKstd hKpos rho hsmooth hrho
  refine ⟨c₀, fun SR hSR φ hφ Tp hTp Ω hΩ τ S hS => ?_⟩
  have hΔ : (SR : Set (characterLattice T)) ∩ simpleRelativeRoots i ν = SR :=
    Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp (hSR h)
  have e : rationalImage F (𝓕.p (𝓕.finsetIndex SR)) =
      rationalImage F (Standard.parabolicHom i ν (SR : Set (characterLattice T))) := by
    change rationalImage F
      (Standard.parabolicHom i ν ((SR : Set (characterLattice T)) ∩ simpleRelativeRoots i ν)) = _
    exact congrArg (fun J => rationalImage F (Standard.parabolicHom i ν J)) hΔ
  have hφ' : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set (characterLattice T))),
      ∀ x, φ (r * x) = φ x := fun r hr x =>
    hφ.1 r (𝓕.rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl (e ▸ hr)) x
  exact exists_norm_relativeTruncation_positiveTorusMap_mul_le hG hi hν hK₀ hρ D rho SR hSR Tp hφ'
    (hc₀ SR hSR φ hφ Tp hTp) Ω hΩ τ S hS

end Langlands.Global.ArthurTruncation
