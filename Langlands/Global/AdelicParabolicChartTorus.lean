import Langlands.Global.AdelicRelativeIwasawaHeight
import Langlands.Global.AdelicNestedSplitHaarCoordinates
import Langlands.Global.AdelicLeviSiegelChamberGrowth
import Langlands.Global.AdelicSiegelDominatedIntegrabilityProof
import Langlands.Global.AdelicNormOneSiegelIntegrability
import Langlands.Global.RelativeRootChamberLog
import Langlands.Global.AdelicSiegelNormOne
import Langlands.Global.ArthurTruncationCentralTranslation
import Langlands.Global.AdelicRelativePositiveLog
import Langlands.Global.AdelicCharacteristicHeightLift

/-! # Torus points and heights on the Siegel chart of a parabolic quotient

Let `P = M U` be a standard parabolic subgroup of a standard parabolic family, `B ≅ A_P^G` its
relative positive split component with coroot coordinates `y ∈ ℝ^{Δ_P}`
(`relativeSplitCoordinatesEquiv`), and `(T₁, k)` an algebraic Siegel setup of `M`. The points
`n · b · b_M(x) y · k` with `n ∈ U(𝔸)`, `b ∈ B`, `x` in the positive Siegel torus of `M`,
`y ∈ M(𝔸)` and `k ∈ K` are the points at which an integral over `P(F) \ G(𝔸)¹` is estimated on a
Siegel chart. This module computes the minimal Iwasawa height of these points and the torus point
`b · b_M(x)` of `G`:

* `minimalHeight_chart`: `H₀(n · b · m · k) = H_P(b) + H₀(m)` for `m ∈ M(𝔸)`, where
  `H_P(b) = ∑_{α ∈ Δ_P} y_α α̌_P` is the relative split vector of the coordinates of `b`;
* `exists_chartTorusPoint`: `b · b_M(x)` is a positive torus point `a` of `G` with
  `H₀(a) = H_P(b) + H₀(b_M(x))`;
* `eval_minimalHeight_positiveMap`, `minimalHeight_positiveMap_mem`: the simple roots of `M`
  evaluate on `H₀(b_M(x))` to the logarithms `log |β(x)|`, and `H₀(b_M(x))` lies in `𝔞_0^P`;
* the weights `ϖ_α` (`α ∈ Δ_P`) and the projection `H ↦ H_P` on the two summands
  `H_P(b) ∈ 𝔞_P` and `H₀(b_M(x)) ∈ 𝔞_0^P`;
* linear bounds for linear forms on both summands (`exists_abs_relativeSplitVector_le`,
  `exists_abs_le_of_mem_corootSubspace`);
* `exists_leviChamber_exp_le`: on the chamber of the Siegel torus of `M`, for `n` large the decay
  `e^{-n ∑_{β ∈ Δ_0^P} log |β(x)|}` times `e^{ρ σ(x)}` is at most a constant times
  `δ(x) σ(x)^{-d}`, where `σ(x) = 1 + ∑ |log |β(x)||` and `δ` is the modulus of the Siegel torus.

Points of this shape represent `P(F) \ G(𝔸)` in the proof of Lemma 5.1 of J. Arthur, *A trace
formula for reductive groups I*, Duke Math. J. 45 (1978), printed p. 936. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Global

/-- For `c ≤ t`, `|t| ≤ t + 2|c|`. -/
theorem abs_le_add_two_abs_of_le {t c : ℝ} (h : c ≤ t) : |t| ≤ t + 2 * |c| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    linarith [abs_nonneg c]
  · rw [abs_of_neg ht]
    linarith [neg_le_abs c]

/-- **Linear forms on a subspace with injective coordinates.** Let `W` be a subspace of a real
vector space and `f_i` finitely many linear forms whose common kernel meets `W` only in `0`. Every
linear form `g` is bounded on `W` by a constant times a common bound for the `|f_i|`. -/
theorem exists_abs_le_mul_of_forall_eq_zero {V Idx : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype Idx] (W : Submodule ℝ V) (f : Idx → V →ₗ[ℝ] ℝ)
    (hf : ∀ w ∈ W, (∀ i, f i w = 0) → w = 0) (g : V →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ W, ∀ R : ℝ, 0 ≤ R → (∀ i, |f i w| ≤ R) → |g w| ≤ C * R := by
  classical
  let Φ : W →ₗ[ℝ] (Idx → ℝ) := LinearMap.pi fun i => (f i).comp W.subtype
  have hΦ (w : W) (i : Idx) : Φ w i = f i w.val := rfl
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    exact hf w.val w.property fun i => by rw [← hΦ, hw]; rfl
  obtain ⟨L, hL⟩ := Φ.exists_leftInverse_of_injective hker
  let h : (Idx → ℝ) →ₗ[ℝ] ℝ := g.comp (W.subtype.comp L)
  let c : Idx → ℝ := fun i => |h fun j => if i = j then 1 else 0|
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  intro w hw R hR hfw
  have hgw : g w = h (Φ ⟨w, hw⟩) := by
    change g w = g ((L.comp Φ) ⟨w, hw⟩).val
    rw [hL, LinearMap.id_apply]
  rw [hgw, LinearMap.pi_apply_eq_sum_univ]
  calc |∑ i, Φ ⟨w, hw⟩ i • h (fun j => if i = j then 1 else 0)|
      ≤ ∑ i, |Φ ⟨w, hw⟩ i • h (fun j => if i = j then 1 else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, R * c i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [smul_eq_mul, abs_mul, hΦ]
        exact mul_le_mul_of_nonneg_right (hfw i) (abs_nonneg _)
    _ = (∑ i, c i) * R := by rw [← Finset.mul_sum, mul_comm]

namespace StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints PositiveRealTorus ArthurRelative
  ArthurTruncation AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  {T₁ : CommGroupScheme (Spec (CommRingCat.of F))} (k : T₁ ⟶ fam.T)

local notation "T" => fam.T
local notation "D" => fam.coroots
local notation "M" => fam.M J
local notation "H₀" => fam.minimalHeight hK
local notation "mG" => map F M G (fam.l J ≫ fam.p J)
local notation "pp" => positivePointMap F M (fam.A J) (fam.a J)
local notation "B" => relativePositiveSubgroup (fam.l J ≫ fam.p J) (fam.a J)
local notation "N" =>
  AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J))
local notation "eB" => fam.relativeSplitCoordinatesEquiv J
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "π" => levelProjection fam.connectedReductive fam.maximalSplit fam.ν D J.val

/-! ### The relative split component -/

/-- A relative split point is the image of a positive torus point of `G` whose minimal height is
the relative split vector of the coroot coordinates of the point. -/
theorem exists_torusPoint_relativeSplitPoint (b : B) :
    ∃ t : intrinsicSubgroup F T, fam.relativeSplitPoint J b = map F fam.T.toGrp G fam.i t.val ∧
      H₀ (map F fam.T.toGrp G fam.i t.val) = fam.relativeSplitVector J (eB b) := by
  obtain ⟨t, ht, hlog⟩ := fam.exists_torusPoint_relativeSplitAdelicPoint J (eB b)
  have hb : fam.relativeSplitAdelicPoint J (eB b) = fam.relativeSplitPoint J b := by
    unfold relativeSplitAdelicPoint relativeSplitPoint
    rw [Homeomorph.symm_apply_apply]
  refine ⟨t, hb.symm.trans ht, ?_⟩
  exact fam.minimalHeight_eq_of_torusLog hK t.val _ hlog

/-- The minimal height of a relative split point is the relative split vector of its coroot
coordinates: `H₀(b) = ∑_{α ∈ Δ_P} y_α α̌_P`. -/
theorem minimalHeight_relativeSplitPoint (b : B) :
    H₀ (fam.relativeSplitPoint J b) = fam.relativeSplitVector J (eB b) := by
  obtain ⟨t, ht, hH⟩ := fam.exists_torusPoint_relativeSplitPoint J hK b
  rw [ht, hH]

/-- **Minimal height on the chart.** For `n ∈ U(𝔸)`, `b ∈ B`, `m ∈ M(𝔸)` and `κ ∈ K`,
`H₀(n · b · m · κ) = H_P(b) + H₀(m)`. -/
theorem minimalHeight_chart (n : N) (b : B) (m : AdelicGroupPoints F M)
    {κ : AdelicGroupPoints F G} (hκ : κ ∈ K) :
    H₀ (n.val * (mG (pp b.val) * mG m) * κ) = fam.relativeSplitVector J (eB b) + H₀ (mG m) := by
  rw [fam.minimalHeight_mul_right hK _ hκ, fam.minimalHeight_relativeRadical_mul J hK]
  change H₀ (fam.relativeSplitPoint J b * mG m) = _
  rw [fam.minimalHeight_relativeSplit_mul J hK, fam.minimalHeight_relativeSplitPoint J hK]

omit [NumberField F] in
/-- The roots of `Δ_0^P` vanish on relative split vectors. -/
theorem eval_relativeSplitVector {β : characterLattice T} (hβ : β ∈ J.val)
    (y : fam.relativeSimpleRoots J → ℝ) : eval T β (fam.relativeSplitVector J y) = 0 := by
  exact (mem_rootAnnihilator _ _).mp (fam.relativeSplitVector_mem J y).1 β hβ

omit [NumberField F] in
/-- The projection `H ↦ H_P` fixes relative split vectors. -/
theorem levelProjection_relativeSplitVector (y : fam.relativeSimpleRoots J → ℝ) :
    π (fam.relativeSplitVector J y) = fam.relativeSplitVector J y := by
  rw [← levelProjection_eq_projectionOnto fam.connectedReductive fam.maximalSplit fam.generic D
    J.property, Submodule.projectionOnto_apply_of_mem_left _ (fam.relativeSplitVector_mem J y).1]

omit [NumberField F] in
/-- A linear form on `𝔞_0` is bounded on relative split vectors by a constant times
`∑_α |y_α|`. -/
theorem exists_abs_relativeSplitVector_le (L : V T →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : fam.relativeSimpleRoots J → ℝ,
      |L (fam.relativeSplitVector J y)| ≤ C * ∑ α, |y α| := by
  let c : fam.relativeSimpleRoots J → ℝ := fun α => |L (fam.projectedSimpleCoroot J α).val|
  refine ⟨∑ α, c α, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y => ?_⟩
  rw [fam.relativeSplitVector_apply J, map_sum]
  calc |∑ α, L (y α • (fam.projectedSimpleCoroot J α).val)|
      ≤ ∑ α, |L (y α • (fam.projectedSimpleCoroot J α).val)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α, |y α| * c α := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, abs_mul]
    _ ≤ ∑ α, (∑ β, |y β|) * c α := by
        refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun β => |y β|) (fun β _ => abs_nonneg _)
          (Finset.mem_univ α)
    _ = (∑ α, c α) * ∑ α, |y α| := by rw [← Finset.mul_sum, mul_comm]

/-! ### The Levi coroot subspace -/

omit [NumberField F] in
/-- The weights `ϖ_α`, `α ∈ Δ_P`, vanish on `𝔞_0^P`. -/
theorem weightCoordinate_eq_zero_of_mem_corootSubspace {v : V T}
    (hv : v ∈ corootSubspace D J.val) (α : fam.relativeSimpleRoots J) :
    fam.weightCoordinate J v α = 0 := by
  classical
  have he : (simpleFinset fam.ν fam.connectedReductive fam.maximalSplit :
      Set (characterLattice T)) = Δ := Set.ext fun _ => mem_simpleFinset _ _
  unfold weightCoordinate
  rw [he]
  apply LinearMap.mem_ker.mp
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨β, hβ, rfl⟩
  have ha := Finset.mem_filter.mp α.property
  have haD := (mem_simpleFinset _ _).mp ha.1
  have hne : α.val ≠ β.val := fun he => ha.2 (he.symm ▸ (show β.val ∈ J.val from hβ))
  apply LinearMap.mem_ker.mpr
  rw [weight_coroot fam.connectedReductive fam.maximalSplit D fam.generic
    subset_rfl haD β (J.property hβ), ite_eq_right hne]

omit [NumberField F] in
/-- The projection `H ↦ H_P` vanishes on `𝔞_0^P`. -/
theorem levelProjection_eq_zero_of_mem_corootSubspace {v : V T}
    (hv : v ∈ corootSubspace D J.val) : π v = 0 := by
  rw [← levelProjection_eq_projectionOnto fam.connectedReductive fam.maximalSplit fam.generic D
    J.property, Submodule.projectionOnto_apply_of_mem_right _ hv, ZeroMemClass.coe_zero]

omit [NumberField F] in
/-- A linear form on `𝔞_0` is bounded on `𝔞_0^P` by a constant times a common bound for the
roots of `Δ_0^P`: these roots are linearly independent on `𝔞_0^P`. -/
theorem exists_abs_le_of_mem_corootSubspace (L : V T →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ corootSubspace D J.val, ∀ R : ℝ, 0 ≤ R →
      (∀ β ∈ J.val, |eval T β v| ≤ R) → |L v| ≤ C * R := by
  have hfin : J.val.Finite :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).subset J.property
  let : Fintype J.val := hfin.fintype
  have hinj : ∀ v ∈ corootSubspace D J.val,
      (∀ β : J.val, (fun β : J.val => eval T β.val) β v = 0) → v = 0 := by
    intro v hv h0
    have ha : v ∈ aSpace T J.val := (mem_rootAnnihilator _ _).mpr fun β hβ => h0 ⟨β, hβ⟩
    exact Submodule.disjoint_def.mp
      (isCompl_corootSubspace_aSpace fam.connectedReductive fam.maximalSplit fam.generic D
        J.property).disjoint v hv ha
  obtain ⟨C, hC, hbound⟩ := exists_abs_le_mul_of_forall_eq_zero (corootSubspace D J.val)
    (fun β : J.val => eval T β.val) hinj L
  exact ⟨C, hC, fun v hv R hR h => hbound v hv R hR fun β => h β.val β.property⟩

/-! ### The Siegel torus of the Levi -/

section LeviTorus

variable [IsAffineHom (fam.M J).X.hom]

local notation "bM" => positiveMap F M fam.T (fam.torus J) T₁ k
local notation "σM" => siegelRootLogSize (fam.torus J) fam.ν k
local notation "chamberM" => weakSimpleRootChamber F T₁ fam.T k M (fam.torus J) fam.ν

omit [IsAffineHom (fam.M J).X.hom] in
/-- A positive point of the Siegel torus of `M` is, in `G`, the image of a torus point of `G`. -/
theorem map_positiveMap_eq (x : intrinsicSubgroup F T₁) :
    mG (bM x) = map F fam.T.toGrp G fam.i
      (map F T₁.toGrp fam.T.toGrp (CommGroupScheme.groupHom k) x.val) := by
  change mG (map F T₁.toGrp M (CommGroupScheme.groupHom k ≫ fam.torus J) x.val) = _
  rw [← map_comp_apply_of_hom, Category.assoc, fam.torus_comp J, map_comp_apply_of_hom]

/-- Left multiplication by a torus point adds its minimal height. -/
theorem minimalHeight_torus_mul (t : AdelicGroupPoints F fam.T.toGrp)
    (g : AdelicGroupPoints F G) :
    H₀ (map F fam.T.toGrp G fam.i t * g) = H₀ (map F fam.T.toGrp G fam.i t) + H₀ g := by
  have h : map F fam.T.toGrp G fam.i t =
      map F (Standard.parabolicScheme fam.i fam.ν ∅) G (Standard.parabolicHom fam.i fam.ν ∅)
        (map F fam.T.toGrp _ (torusToStandardParabolic F G fam.T fam.i fam.ν) t) := by
    rw [← map_comp_apply_of_hom, torusToStandardParabolic_comp]
  rw [h, fam.minimalHeight_map_mul hK]

omit [IsAffineHom (fam.M J).X.hom] in
/-- The root coordinates of the minimal height of a positive point of the Siegel torus of `M` are
the logarithms of the roots on the point. -/
theorem eval_minimalHeight_positiveMap (x : intrinsicSubgroup F T₁) (β : characterLattice T) :
    eval T β (H₀ (mG (bM x))) = characterLog F T₁.toGrp x.val (k ≫ β) := by
  rw [fam.map_positiveMap_eq J k x]
  unfold minimalHeight
  rw [eval_height_torus, realParameterPairing_tmul, one_mul, characterLog_map]
  rfl

/-- The minimal height of a positive point of the Siegel torus of `M` lies in `𝔞_0^P`. -/
theorem minimalHeight_positiveMap_mem
    (hsetupM : IsSiegelAlgebraicSetup F M T (fam.torus J) fam.ν T₁ k)
    (x : intrinsicSubgroup F T₁) : H₀ (mG (bM x)) ∈ corootSubspace D J.val :=
  fam.minimalHeight_normOneLevi_mem J hK
    ⟨bM x, hsetupM.positiveMap_mem_normOne F M fam.T (fam.torus J) fam.ν T₁ k x⟩

omit [IsAffineHom (fam.M J).X.hom] in
/-- Multiplication by a positive point of the Siegel torus of `M` adds its minimal height. -/
theorem minimalHeight_positiveMap_mul (x : intrinsicSubgroup F T₁) (m : AdelicGroupPoints F M) :
    H₀ (mG (bM x * m)) = H₀ (mG (bM x)) + H₀ (mG m) := by
  rw [map_mul, fam.map_positiveMap_eq J k x, fam.minimalHeight_torus_mul hK]

omit [IsAffineHom (fam.M J).X.hom] in
/-- **The torus point of the chart.** For `b ∈ B` and a positive point `x` of the Siegel torus of
`M`, `b · b_M(x)` is the image of a positive torus point `a` of `G`, and
`H₀(a) = H_P(b) + H₀(b_M(x))`. -/
theorem exists_chartTorusPoint (b : B) (x : intrinsicSubgroup F T₁) :
    ∃ a : intrinsicSubgroup F T,
      mG (pp b.val) * mG (bM x) = map F fam.T.toGrp G fam.i a.val ∧
      H₀ (map F fam.T.toGrp G fam.i a.val) =
        fam.relativeSplitVector J (eB b) + H₀ (mG (bM x)) := by
  obtain ⟨t, ht, hH⟩ := fam.exists_torusPoint_relativeSplitPoint J hK b
  let bT : intrinsicSubgroup F T :=
    ⟨map F T₁.toGrp fam.T.toGrp (CommGroupScheme.groupHom k) x.val,
    map_intrinsicSubgroup_le F T₁ fam.T k ⟨x.val, x.property, rfl⟩⟩
  have hx : mG (bM x) = map F fam.T.toGrp G fam.i bT.val := fam.map_positiveMap_eq J k x
  refine ⟨t * bT, ?_, ?_⟩
  · change fam.relativeSplitPoint J b * mG (bM x) = _
    rw [ht, hx, Subgroup.coe_mul, map_mul]
  · rw [Subgroup.coe_mul, map_mul, fam.minimalHeight_torus_mul hK, hH, hx]

/-- **Decay on the chamber of the Levi.** Let `S` enumerate `Δ_0^P`. For every positive threshold `t`,
growth rate `ρ` and power `d` there is `n` such that on the chamber of the Siegel torus of `M`
with threshold `t`, `e^{ρ σ(x) - n ∑_{β ∈ S} log |β(x)|} ≤ C δ(x) σ(x)^{-d}`, where `δ` is the
modulus of the Siegel torus of `M` and `σ(x) = 1 + ∑_β |log |β(x)||`. -/
theorem exists_leviChamber_exp_le {S : Finset (characterLattice T)}
    (hS : ∀ β, β ∈ S ↔ β ∈ J.val) (t : ℝ≥0ˣ) (ρ : ℝ) (d : ℕ) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ chamberM t,
      Real.exp (ρ * σM x - n * ∑ β ∈ S, characterLog F T₁.toGrp x.val (k ≫ β)) ≤
        C * ((siegelModulusNN (i := fam.torus J) (ν := fam.ν) (j := k) x : ℝ≥0) : ℝ) *
          (σM x)⁻¹ ^ d := by
  classical
  have hRoots : simpleRelativeRoots (fam.torus J) fam.ν = (S : Set (characterLattice T)) := by
    rw [fam.simpleRelativeRoots_torus_eq J]
    ext β
    exact (hS β).symm
  have hfinM : (simpleRelativeRoots (fam.torus J) fam.ν).Finite := by
    rw [hRoots]
    exact S.finite_toSet
  let : Fintype (simpleRelativeRoots (fam.torus J) fam.ν) := hfinM.fintype
  obtain ⟨e, -, hexp⟩ := exists_simpleRoot_exponents (G := M) (fam.torus J) fam.ν k
    fam.maximalSplit.isSplitSubtorus.1
  let c : ℝ := |Real.log ((t : ℝ≥0) : ℝ)|
  let E : ℝ := ∑ α, (e α : ℝ)
  let n : ℕ := ⌈ρ + d⌉₊
  refine ⟨n, Real.exp (ρ + 2 * n * c * S.card + E * c), (Real.exp_pos _).le, ?_⟩
  intro x hx
  let rl : characterLattice T → ℝ := fun β => characterLog F T₁.toGrp x.val (k ≫ β)
  have hlog : ∀ β ∈ S, Real.log ((t : ℝ≥0) : ℝ) ≤ rl β := by
    intro β hβ
    have h := (mem_weakSimpleRootChamber_iff_log F T₁ fam.T k M (fam.torus J) fam.ν t x).mp hx
    exact h β (by rw [hRoots]; exact hβ)
  let s : ℝ := ∑ β ∈ S, |rl β|
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hσ : σM x = 1 + s := by
    have h1 : (∑ᶠ α : simpleRelativeRoots (fam.torus J) fam.ν, |rl α.val|) = s := by
      rw [finsum_set_coe_eq_finsum_mem (f := fun β => |rl β|), hRoots, finsum_mem_coe_finset]
    exact congrArg (1 + ·) h1
  have hsum : s - 2 * c * S.card ≤ ∑ β ∈ S, rl β := by
    have h : ∀ β ∈ S, |rl β| ≤ rl β + 2 * c := fun β hβ => abs_le_add_two_abs_of_le (hlog β hβ)
    have h2 := Finset.sum_le_sum h
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  -- The modulus is bounded below on the chamber.
  have hδ : Real.exp (-(E * c)) ≤
      ((siegelModulusNN (i := fam.torus J) (ν := fam.ν) (j := k) x : ℝ≥0) : ℝ) := by
    have hmod : ((siegelModulusNN (i := fam.torus J) (ν := fam.ν) (j := k) x : ℝ≥0) : ℝ) =
        ∏ α : simpleRelativeRoots (fam.torus J) fam.ν,
          ((normCharacter F T₁ (k ≫ (α : characterLattice T)) x.val : ℝ≥0) : ℝ) ^ e α := by
      rw [siegelModulusNN, hexp x.val, NNReal.coe_prod]
      simp only [NNReal.coe_pow]
    have hEc : -(E * c) = ∑ α, -((e α : ℝ) * c) := by
      simp only [E, Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hmod, hEc, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun α _ => (Real.exp_pos _).le) fun α _ => ?_
    have hpos : (0 : ℝ) < ((normCharacter F T₁ (k ≫ (α : characterLattice T)) x.val : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
    have hαS : (α : characterLattice T) ∈ S :=
      Finset.mem_coe.mp ((Set.ext_iff.mp hRoots _).mp α.property)
    have hrl : Real.log ((normCharacter F T₁ (k ≫ (α : characterLattice T)) x.val : ℝ≥0) : ℝ) =
        rl α := rfl
    rw [← Real.exp_log hpos, ← Real.exp_nat_mul, hrl]
    apply Real.exp_le_exp.mpr
    have h1 := hlog α hαS
    have h2 : -c ≤ Real.log ((t : ℝ≥0) : ℝ) := neg_abs_le _
    have he : (0 : ℝ) ≤ e α := Nat.cast_nonneg _
    nlinarith
  -- The power of `σ` is absorbed by an exponential.
  have hσpos : 0 < σM x := by rw [hσ]; linarith
  have hpow : (σM x) ^ d ≤ Real.exp (d * s) := by
    rw [hσ, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp s]) d
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hσpos d)]
  have hn : ρ + d ≤ n := Nat.le_ceil _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc Real.exp (ρ * σM x - n * ∑ β ∈ S, rl β) * σM x ^ d
      ≤ Real.exp (ρ * σM x - n * ∑ β ∈ S, rl β) * Real.exp (d * s) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (ρ * σM x - n * ∑ β ∈ S, rl β + d * s) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (ρ + 2 * n * c * S.card) := by
        apply Real.exp_le_exp.mpr
        rw [hσ]
        nlinarith [mul_le_mul_of_nonneg_left hsum hn0, mul_nonneg (sub_nonneg.mpr hn) hs]
    _ = Real.exp (ρ + 2 * n * c * S.card + E * c) * Real.exp (-(E * c)) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ (Real.exp_pos _).le

end LeviTorus

end StandardParabolicFamily

end Langlands.Global
