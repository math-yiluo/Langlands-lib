import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.Uniqueness
import Langlands.Geometry.Building.OmegaCompatibleApartmentComparison
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.Geometry.Building.CentralizerNormKernelConstruction
import Langlands.Geometry.Building.CentralizerDatumOfStructure
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.Representation.Plancherel.SplitComponentLatticeBridge
import Langlands.BruhatTits.RationalPoints.BoundedSetOperations

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building.ApartmentEmbedding

open ValuationBuildingData

attribute [local instance] ValuationBuildingData.metricRootFintype
  RootTranslationMetric.normedAddCommGroup RootTranslationMetric.normedSpace
  ValuationBuildingData.apartmentMetricSpace ValuationBuildingData.apartmentNormedAddTorsor

section Valuation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {Z : GroupScheme (Spec (CommRingCat.of F))}

/-- If restriction of rational characters along `s : T → Z` is injective, with `T` split, then
the power of every point of `Z(F)` by the index of the restriction is the product of the image of
a lattice point `c(ϖ)` of `T` and a point of `Z(F)^1`. -/
theorem exists_pow_eq_map_latticeSection_mul (s : T.toGrp ⟶ Z) (hT : IsSplitTorus T.toGrp)
    (hinj : Function.Injective (characterRestrict s)) (x : rationalPoints Z) :
    ∃ (c : cocharacterLattice T) (k : rationalPoints Z), k ∈ rationalCommonNormKernel Z ∧
      x ^ (characterRestrict s).range.index =
        rationalPoints.map s
          (CocharacterUniformizer.latticeSection F T (Multiplicative.ofAdd c)) * k := by
  let y : rationalCharacterValuationImage Z := ⟨rationalCharacterValuation Z x, x, rfl⟩
  obtain ⟨t, ht⟩ := RenardCartan.pow_index_mem_splitValuationImage s hT hinj y
  obtain ⟨c, hc⟩ := RenardCartan.exists_rationalCharacterValuation_map_eq s hT t
  have hv : rationalCharacterValuation Z (rationalPoints.map s
      (CocharacterUniformizer.latticeSection F T (Multiplicative.ofAdd c))) =
      rationalCharacterValuation Z (x ^ (characterRestrict s).range.index) := by
    have h := congrArg Subtype.val ht
    change rationalCharacterValuation Z (rationalPoints.map s t) =
      (rationalCharacterValuation Z x) ^ (characterRestrict s).range.index at h
    rw [map_pow, ← h]
    exact hc
  refine ⟨c, (rationalPoints.map s (CocharacterUniformizer.latticeSection F T
    (Multiplicative.ofAdd c)))⁻¹ * x ^ (characterRestrict s).range.index, ?_, ?_⟩
  · rw [← rationalCharacterValuation_ker, MonoidHom.mem_ker, map_mul, map_inv, hv,
      inv_mul_cancel]
  · rw [mul_inv_cancel_left]

end Valuation

section Bounded

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
  {B : ValuationBuildingData M} {m : MetricSpace B.ReducedBuilding}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- An element of `M(F)` that fixes a point of the building and acts on a chart by a translation
`v ↦ u + v` moves the chart by a translation `φ_* u` that vanishes modulo the roots: the
distance from a chart point to its images under the powers of the element is unbounded
otherwise. -/
theorem IsChartMetric.mk_cocharacterMapReal_eq_zero_of_smul_eq (hm : IsChartMetric B m)
    (h : rationalPoints M) (φ : T ⟶ B.S) (y₀ : B.Apartment) {g : rationalPoints M} {u : V T}
    (hg : ∀ v : V T, g • B.chartTranslate h φ y₀ v = B.chartTranslate h φ y₀ (u + v))
    {p : B.ReducedBuilding} (hp : g • p = p) :
    (Submodule.Quotient.mk (cocharacterMapReal φ u) : TranslationSpace B.i) = 0 := by
  let _ : MetricSpace B.ReducedBuilding := m
  have hpow : ∀ r : ℕ, g ^ r • B.chartTranslate h φ y₀ 0 =
      B.chartTranslate h φ y₀ ((r : ℝ) • u) := by
    intro r
    induction r with
    | zero => rw [pow_zero, one_smul, Nat.cast_zero, zero_smul]
    | succ r ih =>
      rw [pow_succ', mul_smul, ih, hg, Nat.cast_succ, add_smul, one_smul, add_comm]
  have hpp : ∀ r : ℕ, g ^ r • p = p := by
    intro r
    induction r with
    | zero => rw [pow_zero, one_smul]
    | succ r ih => rw [pow_succ', mul_smul, ih, hp]
  have hbound : ∀ r : ℕ,
      (r : ℝ) * ‖(Submodule.Quotient.mk (cocharacterMapReal φ u) : TranslationSpace B.i)‖ ≤
        2 * dist (B.chartTranslate h φ y₀ 0) p := by
    intro r
    have h1 := dist_triangle (B.chartTranslate h φ y₀ 0) p (g ^ r • B.chartTranslate h φ y₀ 0)
    have h2 : dist p (g ^ r • B.chartTranslate h φ y₀ 0) =
        dist (B.chartTranslate h φ y₀ 0) p := by
      rw [dist_comm]
      conv_lhs => rw [← hpp r]
      exact hm.smul _ _ _
    have h3 : dist (B.chartTranslate h φ y₀ 0) (g ^ r • B.chartTranslate h φ y₀ 0) =
        (r : ℝ) * ‖(Submodule.Quotient.mk (cocharacterMapReal φ u) : TranslationSpace B.i)‖ := by
      rw [hpow, hm.dist_chartTranslate, zero_sub, ← neg_smul, norm_mk_cocharacterMapReal_smul,
        abs_neg, Nat.abs_cast]
    linarith
  by_contra hne
  have hpos := norm_pos_iff.2 hne
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * dist (B.chartTranslate h φ y₀ 0) p /
    ‖(Submodule.Quotient.mk (cocharacterMapReal φ u) : TranslationSpace B.i)‖)
  rw [div_lt_iff₀ hpos] at hr
  linarith [hbound r]

end Bounded

section Chart

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {BG : ValuationBuildingData G} {BM : ValuationBuildingData M} {eM : G ⟶ M}
  {h : rationalPoints M} {φ : BG.S ⟶ BM.S}

/-- The linear map `V(S)/V(S)^Φ → V(S')/V(S')^Φ` induced by `φ_*`, when `φ_*` maps the common
kernel of the roots of `(G, S)` into that of the roots of `(M, S')`. -/
def chartLinear (φ : BG.S ⟶ BM.S)
    (hL : rootAnnihilator BG.i ≤ (rootAnnihilator BM.i).comap (cocharacterMapReal φ)) :
    TranslationSpace BG.i →ₗ[ℝ] TranslationSpace BM.i :=
  (rootAnnihilator BG.i).mapQ (rootAnnihilator BM.i) (cocharacterMapReal φ) hL

/-- The chart `t ↦ h · (φ_* t + y₀)` of `B(M)` on `V(S)/V(S)^Φ`. -/
def chartPoint (h : rationalPoints M) (y₀ : BM.Apartment)
    (hL : rootAnnihilator BG.i ≤ (rootAnnihilator BM.i).comap (cocharacterMapReal φ))
    (t : TranslationSpace BG.i) : BM.ReducedBuilding :=
  BM.translatedApartmentMap h (chartLinear φ hL t +ᵥ y₀)

variable {y₀ : BM.Apartment}
  {hL : rootAnnihilator BG.i ≤ (rootAnnihilator BM.i).comap (cocharacterMapReal φ)}

/-- On the class of `v ∈ V(S)` the chart is the translate `h · (φ_* v + y₀)`. -/
theorem chartPoint_mk (v : V BG.S) :
    chartPoint h y₀ hL (Submodule.Quotient.mk v) = BM.chartTranslate h φ y₀ v :=
  rfl

/-- The chart sends `0` to the base point `h · y₀`. -/
theorem chartPoint_zero : chartPoint h y₀ hL 0 = BM.translatedApartmentMap h y₀ := by
  rw [← Submodule.Quotient.mk_zero, chartPoint_mk, chartTranslate_zero]

/-- The induced linear map is injective (it is the derivative of KP's embedding). -/
theorem chartLinear_injective [Mono eM.hom.hom] (hφ : IsChartTorusMap BG BM eM 1 h φ) :
    Function.Injective (chartLinear φ hL) := by
  refine (injective_iff_map_eq_zero (chartLinear φ hL)).2 fun t => ?_
  induction t using Submodule.Quotient.induction_on with
  | H v =>
  intro ht
  change (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace BM.i) = 0 at ht
  rw [Submodule.Quotient.mk_eq_zero] at ht ⊢
  exact mem_rootAnnihilator_of_cocharacterMapReal_mem BM.isConnectedReductive hφ ht

/-- The chart is injective when the induced linear map is: apartment maps are injective. -/
theorem chartPoint_injective (hinj : Function.Injective (chartLinear φ hL)) :
    Function.Injective (chartPoint h y₀ hL) := by
  intro s t hst
  change h • BM.apartmentMap _ = h • BM.apartmentMap _ at hst
  have h1 := BM.apartment.apartmentMap_injective BM.isConnectedReductive BM.isMaximalSplitTorus
    (MulAction.injective h hst)
  exact hinj (vadd_right_cancel y₀ h1)

/-- If `e_M(n)` moves `h · y₀` to the chart point `u`, then it acts on the chart by
`t ↦ u + n · t`. -/
theorem IsChartMetric.smul_chartPoint {m : MetricSpace BM.ReducedBuilding}
    (hm : IsChartMetric BM m) (hφ : IsChartTorusMap BG BM eM 1 h φ) (n : normalizerPoints BG.i)
    (u : V BG.S)
    (hu : rationalPoints.map eM (n : rationalPoints G) • BM.translatedApartmentMap h y₀ =
      BM.chartTranslate h φ y₀ u)
    (t : TranslationSpace BG.i) :
    rationalPoints.map eM (n : rationalPoints G) • chartPoint h y₀ hL t =
      chartPoint h y₀ hL (Submodule.Quotient.mk u + translationAction BG.i n t) := by
  induction t using Submodule.Quotient.induction_on with
  | H v =>
  rw [chartPoint_mk, hm.normalizer_smul_chartTranslate_eq hφ n y₀ u hu v, translationAction_mk,
    ← Submodule.Quotient.mk_add]
  rfl

end Chart

section Existence

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  {BG : ValuationBuildingData G} {BM : ValuationBuildingData M} {eM : G ⟶ M}
  {h : rationalPoints M} {φ : BG.S ⟶ BM.S}

local instance existenceAffine : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom

local instance existenceAffineG : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

/-- Points of the centralizer act trivially on `V(S)/V(S)^Φ`. -/
theorem translationAction_toNormalizer (z : rationalPoints BG.centralizer.Z) (t : TranslationSpace BG.i) :
    translationAction BG.i (BG.centralizer.toNormalizer z) t = t := by
  induction t using Submodule.Quotient.induction_on with
  | H v =>
  rw [translationAction_mk]
  congr 1
  change normalizerAction BG.i (BG.centralizer.toNormalizer z) v = v
  have hz : ((BG.centralizer.toNormalizer z : normalizerPoints BG.i) : rationalPoints G) ∈
      centralizerPoints BG.i :=
    map_mem_centralizerPoints BG.centralizer.isRepresentedBy z
  rw [normalizerAction_eq_one_of_mem_centralizerPoints BG.i hz]
  rfl

/-- A point of `Z(F)^1` acting on the chart by the translation `u` has `u ∈ V(S)^Φ`: its image in
`M(F)` lies in a bounded subgroup, which fixes a point of `B(M)`. -/
theorem mk_eq_zero_of_mem_rationalCommonNormKernel {m : MetricSpace BM.ReducedBuilding}
    (hm : IsChartMetric BM m) (y₀ : BM.Apartment)
    {hL : rootAnnihilator BG.i ≤ (rootAnnihilator BM.i).comap (cocharacterMapReal φ)}
    (hLinj : Function.Injective (chartLinear φ hL))
    (hfix : ∀ H : Subgroup (rationalPoints M),
      IsAlgebraicallyBounded F M.X (H : Set (rationalPoints M)) →
        ∃ p : BM.ReducedBuilding, ∀ g ∈ H, g • p = p)
    {k : rationalPoints BG.centralizer.Z} (hk : k ∈ rationalCommonNormKernel BG.centralizer.Z)
    {u : V BG.S}
    (hg : ∀ v : V BG.S,
      rationalPoints.map eM (BG.centralizer.toNormalizer k : rationalPoints G) •
        BM.chartTranslate h φ y₀ v = BM.chartTranslate h φ y₀ (u + v)) :
    (Submodule.Quotient.mk u : TranslationSpace BG.i) = 0 := by
  let H : Subgroup (rationalPoints M) :=
    ((rationalCommonNormKernel BG.centralizer.Z).map
      (rationalPoints.map BG.centralizer.j)).map (rationalPoints.map eM)
  have hb : IsAlgebraicallyBounded F M.X (H : Set (rationalPoints M)) := by
    simp only [H, Subgroup.coe_map]
    exact BG.isAlgebraicallyBounded_image_centralizerNormKernel.image_rationalPointsMap eM
  obtain ⟨p, hp⟩ := hfix H hb
  have hgp := hp _ (Subgroup.mem_map_of_mem (rationalPoints.map eM)
    (Subgroup.mem_map_of_mem (rationalPoints.map BG.centralizer.j) hk))
  have h0 := hm.mk_cocharacterMapReal_eq_zero_of_smul_eq h φ y₀ hg hgp
  apply hLinj
  rw [map_zero]
  exact h0

/-- KP Proposition 14.4.1(1), existence: a chart of `B(M)` containing `S` whose base point has
`N_G(S)(F)`-stable `V(S)`-orbit yields a `V(S) ⋊ N_G(S)(F)`-equivariant embedding of `A(S)`
through the base point. -/
theorem exists_isNormalizerApartmentEmbedding {m : MetricSpace BM.ReducedBuilding}
    (hm : IsChartMetric BM m) [Mono eM.hom.hom]
    (hL : rootAnnihilator BG.i ≤ (rootAnnihilator BM.i).comap (cocharacterMapReal φ))
    (hfix : ∀ H : Subgroup (rationalPoints M),
      IsAlgebraicallyBounded F M.X (H : Set (rationalPoints M)) →
        ∃ p : BM.ReducedBuilding, ∀ g ∈ H, g • p = p)
    (hφ : IsChartTorusMap BG BM eM 1 h φ) (y₀ : BM.Apartment)
    (hu : ∀ n : normalizerPoints BG.i, ∃ u : V BG.S,
      rationalPoints.map eM (n : rationalPoints G) • BM.translatedApartmentMap h y₀ =
        BM.chartTranslate h φ y₀ u) :
    ∃ Φ : BG.Apartment → BM.ReducedBuilding,
      IsNormalizerApartmentEmbedding BG BM eM Φ ∧
        BM.translatedApartmentMap h y₀ ∈ Set.range Φ := by
  classical
  have hLinj : Function.Injective (chartLinear φ hL) := chartLinear_injective hφ
  have hΨ : Function.Injective (chartPoint h y₀ hL) := chartPoint_injective hLinj
  choose u hu using hu
  let D : normalizerPoints BG.i → TranslationSpace BG.i := fun n => Submodule.Quotient.mk (u n)
  have hD : ∀ (n : normalizerPoints BG.i) (t : TranslationSpace BG.i),
      rationalPoints.map eM (n : rationalPoints G) • chartPoint h y₀ hL t =
        chartPoint h y₀ hL (D n + translationAction BG.i n t) :=
    fun n t => hm.smul_chartPoint hφ n (u n) (hu n) t
  -- `D` is a cocycle
  have hDmul : ∀ n n' : normalizerPoints BG.i,
      D (n * n') = D n + translationAction BG.i n (D n') := by
    intro n n'
    apply hΨ
    have e1 : chartPoint h y₀ hL (D (n * n')) =
        rationalPoints.map eM ((n * n' : normalizerPoints BG.i) : rationalPoints G) •
          chartPoint h y₀ hL 0 := by
      rw [hD, map_zero, add_zero]
    rw [e1, Subgroup.coe_mul, map_mul, mul_smul, hD, map_zero, add_zero, hD]
  -- the defect cocycle against the action on `A(S)`
  let z₀ : BG.Apartment := Classical.arbitrary _
  let c : normalizerPoints BG.i → TranslationSpace BG.i := fun n => D n - (n • z₀ -ᵥ z₀)
  have hcmul : ∀ n n' : normalizerPoints BG.i,
      c (n * n') = c n + translationAction BG.i n (c n') := by
    intro n n'
    simp only [c, hDmul, KPApartmentData.displacement_mul, map_sub]
    abel
  -- its restriction to `Z(F)`
  let δ : rationalPoints BG.centralizer.Z → TranslationSpace BG.i := fun z =>
    D (BG.centralizer.toNormalizer z) - Submodule.Quotient.mk (BG.translation z).toAdd
  have hcδ : ∀ z, c (BG.centralizer.toNormalizer z) = δ z := by
    intro z
    simp only [c, δ]
    rw [BG.isOmegaCompatible.smul_eq_vadd z z₀, vadd_vsub]
  have hδmul : ∀ a b, δ (a * b) = δ a + δ b := by
    intro a b
    simp only [δ, map_mul, hDmul, translationAction_toNormalizer, toAdd_mul,
      Submodule.Quotient.mk_add]
    abel
  have hδone : δ 1 = 0 := by
    have h1 : δ 1 + δ 1 = δ 1 + 0 := by rw [add_zero, ← hδmul, mul_one]
    exact add_left_cancel h1
  have hδpow : ∀ (z : rationalPoints BG.centralizer.Z) (r : ℕ), δ (z ^ r) = r • δ z := by
    intro z r
    induction r with
    | zero => rw [pow_zero, zero_smul, hδone]
    | succ r ih => rw [pow_succ, hδmul, ih, succ_nsmul]
  -- vanishing on the lattice points `c(ϖ)` of `S`
  have hδlat : ∀ cc : cocharacterLattice BG.S,
      δ (rationalPoints.map BG.centralizer.s
        (CocharacterUniformizer.latticeSection F BG.S (Multiplicative.ofAdd cc))) = 0 := by
    intro cc
    have hn : ((BG.centralizer.toNormalizer (rationalPoints.map BG.centralizer.s
        (CocharacterUniformizer.latticeSection F BG.S (Multiplicative.ofAdd cc))) :
          normalizerPoints BG.i) : rationalPoints G) =
        rationalPoints.map BG.i
          (CocharacterUniformizer.latticeSection F BG.S (Multiplicative.ofAdd cc)) := by
      rw [coe_centralizerToNormalizer, ← rationalPoints.map_comp_apply, BG.centralizer.comp_eq]
    have e := hD (BG.centralizer.toNormalizer (rationalPoints.map BG.centralizer.s
        (CocharacterUniformizer.latticeSection F BG.S (Multiplicative.ofAdd cc)))) 0
    rw [map_zero, add_zero, hn, ← Submodule.Quotient.mk_zero, chartPoint_mk,
      hφ.latticeSection_smul_chartTranslate, zero_add, ← chartPoint_mk (hL := hL)] at e
    have e' := hΨ e
    simp only [δ]
    rw [← e', translation_latticeSection, sub_self]
  -- vanishing on `Z(F)^1`
  have hδker : ∀ k ∈ rationalCommonNormKernel BG.centralizer.Z, δ k = 0 := by
    intro k hk
    have hν : BG.translation k = 1 := by
      change k ∈ (centralizerTranslation BG.centralizer.s BG.centralizer.bijective).ker
      rw [centralizerTranslation_ker]
      exact hk
    have hg : ∀ v : V BG.S,
        rationalPoints.map eM (BG.centralizer.toNormalizer k : rationalPoints G) •
          BM.chartTranslate h φ y₀ v = BM.chartTranslate h φ y₀ (u (BG.centralizer.toNormalizer k) + v) := by
      intro v
      have e := hD (BG.centralizer.toNormalizer k) (Submodule.Quotient.mk v)
      rw [translationAction_toNormalizer, ← Submodule.Quotient.mk_add] at e
      exact e
    have h0 := mk_eq_zero_of_mem_rationalCommonNormKernel hm y₀ hLinj hfix hk hg
    simp only [δ]
    rw [hν, toAdd_one, Submodule.Quotient.mk_zero, sub_zero]
    exact h0
  -- vanishing on all of `Z(F)`, by finite index
  obtain ⟨hcen', hmax⟩ := BG.centralizer_isCentral_maximalSplit
  have hcomp : IsSplitComponent BG.centralizer.s := hmax.isSplitComponent hcen'
  have hZ := BG.isConnectedReductive_centralizer
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hZ hcomp
  have hindex := hcomp.finiteIndex_range_characterRestrict hZ
  have hδ : ∀ z, δ z = 0 := by
    intro z
    obtain ⟨cc, k, hk, hz⟩ := exists_pow_eq_map_latticeSection_mul BG.centralizer.s
      BG.isMaximalSplitTorus.1.1 hinj z
    have e := hδpow z (characterRestrict BG.centralizer.s).range.index
    rw [hz, hδmul, hδlat, hδker k hk, add_zero, ← Nat.cast_smul_eq_nsmul ℝ] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast hindex.index_ne_zero)
  have hcZ : ∀ z, c (BG.centralizer.toNormalizer z) = 0 := fun z => (hcδ z).trans (hδ z)
  -- `c` is constant on the fibres of `N(F) → W`
  have hfiber : ∀ n n' : normalizerPoints BG.i,
      (QuotientGroup.mk n : relativeWeylGroup BG.i) = QuotientGroup.mk n' → c n = c n' := by
    intro n n' hnn
    have hz : (n'⁻¹ * n : normalizerPoints BG.i) ∈
        (centralizerPoints BG.i).subgroupOf (normalizerPoints BG.i) :=
      QuotientGroup.eq.mp hnn.symm
    rw [Subgroup.mem_subgroupOf, ← torusCentralizer_carrier_base,
      ← BG.centralizer.isRepresentedBy.2] at hz
    change ∃ z : rationalPoints BG.centralizer.Z,
      rationalPoints.map BG.centralizer.j z = ((n'⁻¹ * n : normalizerPoints BG.i) :
        rationalPoints G) at hz
    obtain ⟨z, hz⟩ := hz
    have hnz : BG.centralizer.toNormalizer z = n'⁻¹ * n := Subtype.ext hz
    have hn : n = n' * (n'⁻¹ * n) := by group
    conv_lhs => rw [hn]
    rw [hcmul, ← hnz, hcZ, map_zero, add_zero]
  -- the average over the finite relative Weyl group
  have := BG.isConnectedReductive.finite_relativeWeylGroup BG.i BG.isMaximalSplitTorus
  let := Fintype.ofFinite (relativeWeylGroup BG.i)
  let τ : TranslationSpace BG.i := FiniteQuotientAffineComparison.average
    (QuotientGroup.mk' ((centralizerPoints BG.i).subgroupOf (normalizerPoints BG.i)))
    (QuotientGroup.mk'_surjective _) c
  have hτ : ∀ n, c n + translationAction BG.i n τ = τ :=
    FiniteQuotientAffineComparison.average_spec _ _ (translationAction BG.i) c hcmul hfiber
  -- the embedding
  let Φ : BG.Apartment → BM.ReducedBuilding := fun z => chartPoint h y₀ hL ((z -ᵥ z₀) + τ)
  refine ⟨Φ, ⟨⟨h, φ, hφ, fun z => chartLinear φ hL ((z -ᵥ z₀) + τ) +ᵥ y₀, fun z => rfl, ?_⟩,
    ?_, ?_⟩, ?_⟩
  · intro v z
    beta_reduce
    rw [vadd_vsub_assoc, add_assoc, map_add, add_vadd]
    rfl
  · intro n z
    show chartPoint h y₀ hL ((n • z -ᵥ z₀) + τ) =
      rationalPoints.map eM (n : rationalPoints G) • chartPoint h y₀ hL ((z -ᵥ z₀) + τ)
    rw [hD]
    congr 1
    have h1 : n • z -ᵥ z₀ = translationAction BG.i n (z -ᵥ z₀) + (n • z₀ -ᵥ z₀) := by
      rw [← vsub_add_vsub_cancel (n • z) (n • z₀) z₀]
      congr 1
      conv_lhs => rw [← vsub_vadd z z₀, KPApartmentData.smul_vadd]
      rw [vadd_vsub]
    have h2 : D n - (n • z₀ -ᵥ z₀) + translationAction BG.i n τ = τ := hτ n
    rw [h1, map_add]
    calc translationAction BG.i n (z -ᵥ z₀) + (n • z₀ -ᵥ z₀) + τ
        = translationAction BG.i n (z -ᵥ z₀) + (n • z₀ -ᵥ z₀) +
            (D n - (n • z₀ -ᵥ z₀) + translationAction BG.i n τ) := by rw [h2]
      _ = D n + (translationAction BG.i n (z -ᵥ z₀) + translationAction BG.i n τ) := by abel
  · intro z z' hzz
    exact vsub_left_cancel (add_right_cancel (hΨ hzz))
  · refine ⟨(-τ) +ᵥ z₀, ?_⟩
    show chartPoint h y₀ hL ((((-τ) +ᵥ z₀) -ᵥ z₀) + τ) = BM.translatedApartmentMap h y₀
    rw [vadd_vsub, neg_add_cancel, chartPoint_zero]

end Existence

end Langlands.Geometry.Building.ApartmentEmbedding
