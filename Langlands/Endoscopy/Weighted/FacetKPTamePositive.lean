import Langlands.Endoscopy.Weighted.FacetKPTame
import Langlands.Endoscopy.Weighted.FacetKPGraded
import Langlands.Geometry.Building.LatticeTree
import Langlands.Geometry.Building.SplitTorusValuation

/-! # Tame descent of the Moy–Prasad Lie lattices: reduction to positive depth

`KPLieTameDescentStatement` compares `𝔤(F)_{y,r}` with `𝔤(l)_{ι(y), e r}` at every real depth
`r`. This module states its case of positive depth, `KPLieTameDescentPositiveDepthStatement`,
and proves the reduction `kpLieTameDescent_of_positiveDepth`: the general case follows from the
positive one by the periodicity `𝔤_{x,r+n} = 𝔪^n 𝔤_{x,r}` of KP §13.3.1 (KP Proposition 8.5.16),
over `F` and over `l`, since a uniformizer of `F` has normalized `l`-order `e`.

* `pow_smul_mem_lieFiltration_iff`, `mem_lieFiltrationReal_iff_pow_smul_add`,
  `mem_lieFiltrationOnBuilding_iff_pow_smul`: for periodic Lie filtration data and a
  uniformizer `ϖ`, `Z ∈ 𝔤_{y,s}` exactly when `ϖ^m Z ∈ 𝔤_{y,s+m}`, on the apartment at
  non-negative and at real depths, and on the building.
* `mem_lieFiltrationOnBuilding_iff_smul`: the same for any `c ∈ K^×` of normalized order `m`.
* `kpLieTameDescent_of_positiveDepth`: the reduction. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie Pointwise

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- **Tamely ramified descent of the Moy–Prasad Lie lattices at positive depth.** The case
`r > 0` of `KPLieTameDescentStatement`, with the same hypotheses. -/
def KPLieTameDescentPositiveDepthStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid → 𝔅.SatisfiesUnramifiedDescent →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l →
      ∀ e : ℕ, IsRamificationIndex F l e → ¬ ringChar 𝓀[F] ∣ e →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
      ∀ emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG,
        𝔅.IsTameDescentEmbedding F l G hG e ρ emb →
      ∀ (hP : (𝔅.datum F G hG).base.SatisfiesApartmentAxioms)
        (hL : (kpLieFiltration (𝔅.datum F G hG) hP).IsAdjointCompatible)
        (hPl : (𝔅.datum l (baseChanged F l G)
          (isConnectedReductive_baseChanged F l G hG)).base.SatisfiesApartmentAxioms)
        (hLl : (kpLieFiltration (𝔅.datum l (baseChanged F l G)
          (isConnectedReductive_baseChanged F l G hG)) hPl).IsAdjointCompatible)
        (y : 𝔅.building F G hG) (r : ℝ), 0 < r → ∀ X : GenericLie 𝒪[F] G,
        X ∈ (kpLieFiltration (𝔅.datum F G hG) hP).lieFiltrationOnBuilding hL y r ↔
          GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X ∈
            (kpLieFiltration (𝔅.datum l (baseChanged F l G)
              (isConnectedReductive_baseChanged F l G hG)) hPl).lieFiltrationOnBuilding hLl
              (emb y) ((e : ℝ) * r)

section Periodicity

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]

/-- Multiplication by a nonzero integer is injective on the pointwise translate of a
lattice: `a • V ∈ a • M ↔ V ∈ M`. -/
theorem smul_mem_pointwise_smul_iff_of_ne_zero {a : 𝒪[K]} (ha : a ≠ 0)
    (M : Submodule 𝒪[K] (GenericLie 𝒪[K] H)) (V : GenericLie 𝒪[K] H) :
    a • V ∈ a • M ↔ V ∈ M := by
  refine ⟨fun h => ?_, fun h => Submodule.smul_mem_pointwise_smul V a M h⟩
  obtain ⟨b, hb, hab⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h
  have ha' : algebraMap 𝒪[K] K a ≠ 0 := by
    simpa using ha
  have : b = V := by
    rw [GenericLie.smul_def, GenericLie.smul_def] at hab
    exact smul_right_injective _ ha' hab
  exact this ▸ hb

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Scalar multiplication by a unit of valuation one preserves membership in a lattice. -/
theorem unit_smul_mem_iff {c : Kˣ} (hc : ValuativeRel.valuation K (c : K) = 1)
    (M : Submodule 𝒪[K] (GenericLie 𝒪[K] H)) (Z : GenericLie 𝒪[K] H) :
    (c : K) • Z ∈ M ↔ Z ∈ M := by
  have hc' : ValuativeRel.valuation K ((c⁻¹ : Kˣ) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hc, inv_one]
  let a : 𝒪[K] := ⟨c, (Valuation.mem_integer_iff _ _).2 hc.le⟩
  let b : 𝒪[K] := ⟨(c⁻¹ : Kˣ), (Valuation.mem_integer_iff _ _).2 hc'.le⟩
  have ha : (c : K) • Z = a • Z := rfl
  constructor
  · intro h
    have hb : b • ((c : K) • Z) = Z := by
      rw [GenericLie.smul_def, smul_smul]
      change (((c⁻¹ : Kˣ) : K) * (c : K)) • Z = Z
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [← hb]
    exact M.smul_mem b h
  · intro h
    rw [ha]
    exact M.smul_mem a h

variable {P : ParahoricBuildingData H} (L : P.LieFiltrationData)

/-- Under periodicity, for a uniformizer `ϖ`, `ϖ^k W ∈ 𝔤_{x,t+k}` exactly when
`W ∈ 𝔤_{x,t}`. -/
theorem pow_smul_mem_lieFiltration_iff (hper : L.IsPeriodic) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (x : P.Apartment) (t : NNReal) (k : ℕ) (W : GenericLie 𝒪[K] H) :
    ϖ ^ k • W ∈ L.lieFiltration x (t + k) ↔ W ∈ L.lieFiltration x t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm : 𝓂[K] = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
    have ht : t + ((k + 1 : ℕ) : NNReal) = (t + k) + 1 := by
      push_cast
      ring
    rw [ht, hper x (t + k), hm, Submodule.ideal_span_singleton_smul, pow_succ', mul_smul,
      smul_mem_pointwise_smul_iff_of_ne_zero hϖ.ne_zero, ih]

/-- Under periodicity, membership in `𝔤_{x,s}` for real `s` is membership of `ϖ^N W` in
`𝔤_{x,s+N}` for every `N ≥ ⌈-s⌉₊`. -/
theorem mem_lieFiltrationReal_iff_pow_smul (hper : L.IsPeriodic) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) (x : P.Apartment) {s : ℝ} {N : ℕ} (hN : indexShift s ≤ N)
    (h0 : 0 ≤ s + N) (W : GenericLie 𝒪[K] H) :
    W ∈ L.lieFiltrationReal x s ↔ ϖ ^ N • W ∈ L.lieFiltration x ⟨s + N, h0⟩ := by
  have hm : 𝓂[K] = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hbase : W ∈ L.lieFiltrationReal x s ↔
      ϖ ^ indexShift s • W ∈ L.lieFiltration x (shiftedIndex s) := by
    rw [mem_lieFiltrationReal, hm, Ideal.span_singleton_pow]
    refine ⟨fun h => h _ (Ideal.mem_span_singleton_self _), fun h a ha => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [mul_smul]
    exact Submodule.smul_mem _ b h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hN
  have hidx : shiftedIndex s + (k : NNReal) = ⟨s + N, h0⟩ := by
    apply NNReal.eq
    change (s + (indexShift s : ℝ)) + (k : ℝ) = s + (N : ℝ)
    rw [hk]
    push_cast
    ring
  rw [hbase, ← hidx, hk, add_comm (indexShift s) k, pow_add, mul_smul,
    pow_smul_mem_lieFiltration_iff L hper hϖ]

/-- Under periodicity, `W ∈ 𝔤_{x,s}` exactly when `ϖ^m W ∈ 𝔤_{x,s+m}`, for real `s`. -/
theorem mem_lieFiltrationReal_iff_pow_smul_add (hper : L.IsPeriodic) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) (x : P.Apartment) (s : ℝ) (m : ℕ) (W : GenericLie 𝒪[K] H) :
    W ∈ L.lieFiltrationReal x s ↔ ϖ ^ m • W ∈ L.lieFiltrationReal x (s + m) := by
  set N' := indexShift (s + m) with hN'
  have h1 : 0 ≤ s + m + N' := add_indexShift_nonneg (s + m)
  have hle : indexShift s ≤ N' + m := by
    refine Nat.ceil_le.2 ?_
    have := Nat.le_ceil (-(s + m))
    push_cast
    linarith
  have h2 : 0 ≤ s + ((N' + m : ℕ) : ℝ) := by
    push_cast
    linarith
  rw [mem_lieFiltrationReal_iff_pow_smul L hper hϖ x hle h2,
    mem_lieFiltrationReal_iff_pow_smul L hper hϖ x le_rfl h1, ← mul_smul, ← pow_add]
  have hidx : (⟨s + ((N' + m : ℕ) : ℝ), h2⟩ : NNReal) = ⟨s + m + N', h1⟩ := by
    apply NNReal.eq
    change s + ((N' + m : ℕ) : ℝ) = s + m + N'
    push_cast
    ring
  rw [hidx]

open private mem_map_adjoint_iff from
  Langlands.Endoscopy.Weighted.FacetKPTame

/-- Under periodicity, on the building, `Z ∈ 𝔤_{y,s}` exactly when `ϖ^m Z ∈ 𝔤_{y,s+m}`. -/
theorem mem_lieFiltrationOnBuilding_iff_pow_smul (hL : L.IsAdjointCompatible)
    (hper : L.IsPeriodic) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (y : P.ReducedBuilding) (s : ℝ)
    (m : ℕ) (Z : GenericLie 𝒪[K] H) :
    Z ∈ lieFiltrationOnBuilding hL y s ↔ ϖ ^ m • Z ∈ lieFiltrationOnBuilding hL y (s + m) := by
  obtain ⟨g, x, rfl⟩ := P.exists_smul_apartmentMap y
  rw [lieFiltrationOnBuilding_smul_apartmentMap, lieFiltrationOnBuilding_smul_apartmentMap,
    mem_map_adjoint_iff, mem_map_adjoint_iff, map_smul]
  exact mem_lieFiltrationReal_iff_pow_smul_add L hper hϖ x s m _

/-- Under periodicity, on the building, `Z ∈ 𝔤_{y,s}` exactly when `c Z ∈ 𝔤_{y,s+m}`, for
every `c ∈ K^×` of normalized order `m ≥ 0`. -/
theorem mem_lieFiltrationOnBuilding_iff_smul (hL : L.IsAdjointCompatible)
    (hper : L.IsPeriodic) (c : Kˣ) (m : ℕ) (hc : localFieldOrder K c = m)
    (y : P.ReducedBuilding) (s : ℝ) (Z : GenericLie 𝒪[K] H) :
    Z ∈ lieFiltrationOnBuilding hL y s ↔
      (c : K) • Z ∈ lieFiltrationOnBuilding hL y (s + m) := by
  let ϖ : 𝒪[K] := LatticeTree.uniformizerInt K
  have hϖ : Irreducible ϖ := LatticeTree.uniformizerInt_irreducible K
  let π : Kˣ := SplitTorusValuation.uniformizerUnit K
  have hπ : (π : K) = algebraMap 𝒪[K] K ϖ := rfl
  have hπ1 : (Plancherel.fieldOrderUnits K π).toAdd = 1 :=
    SplitTorusValuation.fieldOrderUnits_uniformizerUnit K
  have hc' : (Plancherel.fieldOrderUnits K c).toAdd = m := by
    have h : ((Plancherel.fieldOrderUnits K c).toAdd : ℝ) = (m : ℝ) := hc
    exact_mod_cast h
  let u : Kˣ := c * (π ^ m)⁻¹
  have hu : ValuativeRel.valuation K (u : K) = 1 := by
    have hker : u ∈ (Plancherel.fieldOrderUnits K).ker := by
      rw [MonoidHom.mem_ker]
      apply Multiplicative.toAdd.injective
      simp [u, hc', hπ1]
    rw [Plancherel.fieldOrderUnits_ker] at hker
    exact (Valuation.mem_unitGroup_iff (v := ValuativeRel.valuation K) (x := u)).1 hker
  have hcu : (c : K) • Z = (u : K) • (ϖ ^ m • Z) := by
    change (c : K) • Z = (u : K) • (algebraMap 𝒪[K] K (ϖ ^ m) • Z)
    rw [smul_smul, map_pow, ← hπ]
    congr 1
    simp [u]
  rw [hcu, unit_smul_mem_iff hu, ← mem_lieFiltrationOnBuilding_iff_pow_smul L hL hper hϖ]

end Periodicity

/-- **Reduction to positive depth.** `KPLieTameDescentStatement` follows from its case of
positive depth, `KPLieTameDescentPositiveDepthStatement`, by periodicity of the Moy–Prasad
Lie lattices over `F` and over `l`. -/
theorem kpLieTameDescent_of_positiveDepth
    (hpos : KPLieTameDescentPositiveDepthStatement.{u}) : KPLieTameDescentStatement.{u} := by
  intro 𝔅 hV hU F _ _ _ _ l _ _ _ _ _ _ _ hval e he hp G _ hG ρ hρ emb hemb hP hL hPl hLl y r X
  set n : ℕ := ⌈-r⌉₊ + 1 with hn
  have hrn : 0 < r + n := by
    have := Nat.le_ceil (-r)
    rw [hn]
    push_cast
    linarith
  let ϖ : 𝒪[F] := LatticeTree.uniformizerInt F
  have hϖ : Irreducible ϖ := LatticeTree.uniformizerInt_irreducible F
  let π : Fˣ := SplitTorusValuation.uniformizerUnit F
  have hπ : (π : F) = algebraMap 𝒪[F] F ϖ := rfl
  have hπ1 : localFieldOrder F π = 1 := by
    simp [localFieldOrder, π, SplitTorusValuation.fieldOrderUnits_uniformizerUnit]
  let c : lˣ := Units.map (algebraMap F l).toMonoidHom (π ^ n)
  have hc : localFieldOrder l c = ((e * n : ℕ) : ℝ) := by
    rw [he, show localFieldOrder F (π ^ n) = n * localFieldOrder F π by
      simp [localFieldOrder], hπ1]
    push_cast
    ring
  have hbc : GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G (ϖ ^ n • X) =
      (c : l) • GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X := by
    rw [GenericLie.smul_def, GenericLie.baseChangeMap_smul, map_pow, ← hπ]
    simp [c]
  have hF := mem_lieFiltrationOnBuilding_iff_pow_smul _ hL (kpLieFiltration_isPeriodic _ hP) hϖ
    y r n X
  have hl := mem_lieFiltrationOnBuilding_iff_smul _ hLl (kpLieFiltration_isPeriodic _ hPl) c
    (e * n) hc (emb y) ((e : ℝ) * r) (GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X)
  rw [hF, hpos 𝔅 hV hU F l hval e he hp G hG ρ hρ emb hemb hP hL hPl hLl y (r + n) hrn, hbc,
    hl]
  have : (e : ℝ) * (r + n) = (e : ℝ) * r + ((e * n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [this]

end Langlands.Endoscopy.Weighted.Facet
