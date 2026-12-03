import Langlands.Global.AdelicRelativeTruncationSplitOrbit
import Langlands.Global.EisensteinConstantTerm.QuotientUnfolding
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.Representation.Plancherel.ParabolicRepresentedComparison
import Langlands.Global.AdelicIntrinsicStandardFamily
import Langlands.Global.AdelicCharacteristicShellMeasure
import Langlands.Global.AdelicIntrinsicRadicalConstantTerm
import Langlands.Global.ArthurTruncationGammaExpansion
import Langlands.Global.ArthurTruncationLocalBoundedness
import Langlands.Global.ArthurTruncationCancellationProof

/-! # Unfolding the Levi pairing of a term of Arthur's `Γ'` expansion

For discrete subgroups `Λ ≤ Γ` of a second countable topological group `H`, representatives
`ρ_c` of `Λ \ Γ`, a left `Λ`-invariant function `f` and a left `Γ`-invariant function
`G₀ = ∑_c f(ρ_c ·)`, the integral of `G₀` over `Γ \ H` is the integral of `f` over `Λ \ H`,
provided `f` is integrable on `Λ \ H` (`unfold_discreteQuotientMeasure`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ENNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.EisensteinConstantTerm

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Unfolding along nested discrete subgroups, for quotient measures of fundamental
domains.** Let `Λ ≤ Γ` be discrete subgroups of `H`, `μ` a left invariant measure, `ρ_c`
(`c ∈ C`, countable) elements of `Γ` such that every `γ ∈ Γ` lies in exactly one coset `Λ ρ_c`,
`f` a measurable left `Λ`-invariant function and `G₀` a left `Γ`-invariant function with
`G₀(x) = ∑_c f(ρ_c x)`. If `f` is integrable on `Λ \ H`, then `G₀` is integrable on `Γ \ H` and
`∫_{Γ \ H} G₀ = ∫_{Λ \ H} f`. -/
theorem unfold_discreteQuotientMeasure (μ : Measure H) [μ.IsMulLeftInvariant]
    {Λ Γ : Subgroup H} (hΛΓ : Λ ≤ Γ) (hΛ : IsDiscrete (Λ : Set H))
    (hΓ : IsDiscrete (Γ : Set H)) {C : Type*} [Countable C] (ρ : C → H)
    (hρΓ : ∀ c, ρ c ∈ Γ) (hρ : ∀ γ ∈ Γ, ∃! c, γ * (ρ c)⁻¹ ∈ Λ) {f : H → ℂ}
    (hfm : Measurable f) (hf : ∀ (l : Λ) (x : H), f ((l : H) * x) = f x) {G₀ : H → ℂ}
    (hG₀ : ∀ (γ : Γ) (x : H), G₀ ((γ : H) * x) = G₀ x)
    (hG₀f : ∀ x, G₀ x = ∑' c, f (ρ c * x))
    (hint : Integrable (fun x : LeftCosetSpace Λ => f x.out)
      (LeftCosetSpace.discreteQuotientMeasure Λ hΛ μ)) :
    Integrable (fun q : LeftCosetSpace Γ => G₀ q.out)
        (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μ) ∧
      ∫ q, G₀ q.out ∂(LeftCosetSpace.discreteQuotientMeasure Γ hΓ μ) =
        ∫ x, f x.out ∂(LeftCosetSpace.discreteQuotientMeasure Λ hΛ μ) := by
  let t := LeftCosetSpace.fundamentalDomain Γ hΓ
  have htm : MeasurableSet t := LeftCosetSpace.measurableSet_fundamentalDomain Γ hΓ
  have ht : ∀ x, ∃! γ : Γ, (γ : H) * x ∈ t := LeftCosetSpace.fundamentalDomain_unique Γ hΓ
  let A := ⋃ c, ρ c • t
  have hA : IsFundamentalDomain Λ A μ := isFundamentalDomain_iUnion_smul hΛΓ htm ht ρ hρΓ hρ μ
  have hΛA : LeftCosetSpace.discreteQuotientMeasure Λ hΛ μ =
      LeftCosetSpace.quotientMeasure Λ μ A :=
    LeftCosetSpace.discreteQuotientMeasure_eq Λ hΛ μ hA
  rw [hΛA] at hint ⊢
  have hfin : ∫⁻ v in t, ∑' c, ‖f (ρ c * v)‖ₑ ∂μ ≠ ∞ := by
    rw [← lintegral_unfold μ htm ht ρ hρΓ hρ hfm hf]
    exact hint.2.ne
  obtain ⟨-, hInt, hEq⟩ := integral_unfold μ htm ht ρ hρΓ hρ hfm hf hfin
  have hG₀m : Measurable G₀ := by
    rw [funext hG₀f]
    exact Measurable.tsum fun c => hfm.comp (measurable_const_mul _)
  have hpair : (fun q : LeftCosetSpace Γ => G₀ q.out) = LeftCosetSpace.lift Γ G₀ hG₀ :=
    RankinSelbergGlobal.Unfolding.out_eq_lift Γ G₀ hG₀
  have hpm : Measurable (fun q : LeftCosetSpace Γ => G₀ q.out) := by
    rw [hpair]
    exact measurable_from_quotient.mpr hG₀m
  have hrep (v : H) : G₀ (LeftCosetSpace.mk Γ v).out = ∑' c, f (ρ c * v) := by
    rw [← hG₀f]
    exact LeftCosetSpace.out_mk_of_invariant Γ G₀ (fun r hr => hG₀ ⟨r, hr⟩) v
  constructor
  · apply (LeftCosetSpace.integrable_quotientMeasure_iff Γ μ t _ hpm.aestronglyMeasurable).2
    simpa only [hrep] using hInt
  · change ∫ q, G₀ q.out ∂LeftCosetSpace.quotientMeasure Γ μ t = _
    rw [LeftCosetSpace.integral_quotientMeasure Γ μ t _ hpm.aestronglyMeasurable, hEq]
    simp only [hrep]

end Langlands.Global.EisensteinConstantTerm

namespace Langlands.Global.StandardParabolicFamily

open scoped CategoryTheory.MonObj
open Langlands.GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)

private local instance unfoldingMultiplication : IsIso (subgroupMultiplication (fam.l Q) (fam.iU Q)) :=
  Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
    (⟨⟨fam.T, fam.i, fam.ν, Q.val, fam.f Q⟩, fam.isCompatible Q⟩ :
      ParabolicRootPresentation (fam.p Q) (fam.l Q) (fam.a Q)) fam.connectedReductive
    (fam.isUnipotentRadical Q)

/-- **Rational Levi decomposition.** Every rational point `δ` of the standard parabolic `P_Q` is
`n m` with `n` a rational point of its unipotent radical `U_Q` and `m` a rational point of its
Levi subgroup `M_Q`. -/
theorem exists_rationalRadical_mul_levi {δ : AdelicGroupPoints F G}
    (hδ : δ ∈ rationalImage F (fam.p Q)) :
    ∃ m : RationalGroupPoints F (fam.M Q), ∃ n ∈ rationalImage F (fam.iU Q ≫ fam.p Q),
      δ = n * map F (fam.M Q) G (fam.l Q ≫ fam.p Q) (rational F (fam.M Q) m) := by
  obtain ⟨y, hy⟩ := (mem_rationalImage_iff (fam.p Q) δ⁻¹).mp (inv_mem hδ)
  have hdec := leviComponent_mul_radicalComponent (fam.l Q) (fam.iU Q) y
  set m := leviComponent (fam.l Q) (fam.iU Q) y
  set u := radicalComponent (fam.l Q) (fam.iU Q) y
  have h1 : δ⁻¹ = map F (fam.M Q) G (fam.l Q ≫ fam.p Q) (rational F (fam.M Q) m) *
      map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) (rational F (fam.U Q) u) := by
    rw [← hy, ← hdec, map_mul, map_mul]
    rw [← map_rational_affinePointsTarget (fam.l Q) (fam.p Q) m,
      ← map_rational_affinePointsTarget (fam.iU Q) (fam.p Q) u]
    rfl
  refine ⟨m⁻¹, (map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) (rational F (fam.U Q) u))⁻¹,
    inv_mem ⟨u, rfl⟩, ?_⟩
  rw [map_inv, map_inv, ← mul_inv_rev, ← h1, inv_inv]

/-- The image in `G(𝔸)` of a rational point of the Levi subgroup `M_Q` is a rational point of
`P_Q`. -/
theorem map_levi_mem_rationalImage (y : RationalGroupPoints F (fam.M Q)) :
    map F (fam.M Q) G (fam.l Q ≫ fam.p Q) (rational F (fam.M Q) y) ∈ rationalImage F (fam.p Q) :=
  rationalImage_comp_le (fam.l Q) (fam.p Q) ⟨y, rfl⟩

variable {Q} {R : StandardIndex F G fam.i fam.ν} (hRQ : R ≤ Q)

include hRQ in
/-- `U_Q(F) ⊆ P_R(F)` for `R ≤ Q`. -/
theorem rationalImage_radical_le_of_le :
    rationalImage F (fam.iU Q ≫ fam.p Q) ≤ rationalImage F (fam.p R) :=
  rationalImage_le_of_range_le _ _ ((fam.radical_le_of_le hRQ).trans
    (SubgroupFunctor.range_comp_le (fam.iU R) (fam.p R)))

local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q R hRQ

private local instance unfoldingLeviAffineHom : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom

omit [NumberField F] in
/-- The parabolic `(low).p L` of the intrinsic standard family of `M_Q` is the inverse image of
`P_R` in `M_Q`. -/
theorem range_intrinsicParabolic_eq_comap :
    SubgroupFunctor.range ((low).p L) =
      (SubgroupFunctor.range (fam.p R)).comap (fam.l Q ≫ fam.p Q) := by
  rw [((low).isCompatible L).parabolic_eq, (fam.isCompatible R).parabolic_eq]
  exact ((fam.intrinsicStandardRootData Q).2.2.2 R.val hRQ).1

/-- `(R ∩ M_Q)(F) ⊆ R(F)`: the image of a rational point of the intrinsic parabolic. -/
theorem map_intrinsicParabolic_mem_rationalImage
    (z : RationalGroupPoints F ((low).P L)) :
    map F ((low).P L) G ((low).p L ≫ fam.l Q ≫ fam.p Q) (rational F ((low).P L) z) ∈
      rationalImage F (fam.p R) := by
  have h : SubgroupFunctor.range ((low).p L ≫ fam.l Q ≫ fam.p Q) ≤
      SubgroupFunctor.range (fam.p R) := by
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ ((low).p L).hom.hom ∈ (SubgroupFunctor.range ((low).p L)).carrier X :=
      SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [fam.range_intrinsicParabolic_eq_comap hRQ, SubgroupFunctor.mem_comap] at hy
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact hy
  exact rationalImage_le_of_range_le _ _ h ⟨z, rfl⟩

/-- A rational point of `M_Q` whose image lies in `R(F)` lies in `(R ∩ M_Q)(F)`. -/
theorem rationalNormOne_mem_of_map_mem (y : RationalGroupPoints F (fam.M Q))
    (hy : map F (fam.M Q) G (fam.l Q ≫ fam.p Q) (rational F (fam.M Q) y) ∈
      rationalImage F (fam.p R)) :
    rationalNormOne F (fam.M Q) y ∈ parabolicRationalNormOneSubgroup ((low).p L) := by
  obtain ⟨z, hz⟩ := (mem_rationalImage_iff (fam.p R) _).mp hy
  rw [map_rational, map_rational] at hz
  have hz' := rational_injective F G hz
  rw [affinePointsTarget_apply, affinePointsTarget_apply] at hz'
  have hmem : y ≫ (fam.l Q ≫ fam.p Q).hom.hom ∈
      (SubgroupFunctor.range (fam.p R)).carrier _ :=
    SubgroupFunctor.mem_range.mpr ⟨z, hz'⟩
  have hmem' : y ∈ (SubgroupFunctor.range ((low).p L)).carrier _ := by
    rw [fam.range_intrinsicParabolic_eq_comap hRQ, SubgroupFunctor.mem_comap]
    exact hmem
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp hmem'
  refine ⟨rationalNormOne F ((low).P L) w, ⟨w, rfl⟩, ?_⟩
  change mapNormOne F ((low).P L) (fam.M Q) ((low).p L) (rationalNormOne F ((low).P L) w) = _
  rw [mapNormOne_rationalNormOne, affinePointsTarget_apply, hw]

/-- `(R ∩ M_Q)(F) ⊆ R(F)`, for norm-one rational points of the intrinsic parabolic. -/
theorem map_mem_rationalImage_of_mem_parabolicRationalNormOne
    {x : normOneSubgroup F (fam.M Q)} (hx : x ∈ parabolicRationalNormOneSubgroup ((low).p L)) :
    map F (fam.M Q) G (fam.l Q ≫ fam.p Q) (x : AdelicGroupPoints F (fam.M Q)) ∈
      rationalImage F (fam.p R) := by
  obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hx
  change map F (fam.M Q) G (fam.l Q ≫ fam.p Q)
    (map F ((low).P L) (fam.M Q) ((low).p L) (rational F ((low).P L) z)) ∈ _
  rw [← map_comp_apply_of_hom]
  exact fam.map_intrinsicParabolic_mem_rationalImage hRQ z

/-- A norm-one rational point of the intrinsic parabolic is the image of a rational point of
`M_Q`. -/
theorem exists_rational_of_mem_parabolicRationalNormOne
    {x : normOneSubgroup F (fam.M Q)} (hx : x ∈ parabolicRationalNormOneSubgroup ((low).p L)) :
    ∃ y : RationalGroupPoints F (fam.M Q), (x : AdelicGroupPoints F (fam.M Q)) =
      rational F (fam.M Q) y := by
  obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hx
  refine ⟨((low).P L).affinePointsTarget ((low).p L) _ z, ?_⟩
  change map F ((low).P L) (fam.M Q) ((low).p L) (rational F ((low).P L) z) = _
  rw [map_rational]

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global.ArthurTruncation

open scoped CategoryTheory.MonObj
open Langlands.GroupScheme AdelicGroupPoints RealTorusSpace ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

/-- The rational points of the parabolic `P_S` of the canonical family are those of the standard
parabolic `Standard.parabolicHom i ν S`, for `S ⊆ Δ_0`. -/
theorem rationalImage_familyParabolic [IsAffine G.X.left] {S : Finset Roots}
    (hS : S ⊆ simpleFinset ν hG hi) :
    rationalImage F ((𝓕).p ((𝓕).finsetIndex S)) =
      rationalImage F (Standard.parabolicHom i ν (S : Set Roots)) := by
  have hSΔ : (S : Set Roots) ∩ Δ = S :=
    Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp (hS h)
  have he : SubgroupFunctor.range ((𝓕).p ((𝓕).finsetIndex S)) =
      SubgroupFunctor.range (Standard.parabolicHom i ν ((S : Set Roots) ∩ Δ)) :=
    ((𝓕).isCompatible _).parabolic_eq.trans
      (Standard.isRepresentedBy_parabolicHom i ν ((S : Set Roots) ∩ Δ)).2.symm
  have h1 : rationalImage F ((𝓕).p ((𝓕).finsetIndex S)) =
      rationalImage F (Standard.parabolicHom i ν ((S : Set Roots) ∩ Δ)) :=
    le_antisymm (rationalImage_le_of_range_le _ _ he.le) (rationalImage_le_of_range_le _ _ he.ge)
  rw [h1, hSΔ]

section Measurability

omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
/-- Every real linear form applied to `H_0` is continuous. -/
theorem continuous_linear_height (ℓ : V T →ₗ[ℝ] ℝ) :
    Continuous fun g => ℓ (height hi hK hρ g) := by
  obtain ⟨ξ, rfl⟩ := (isPerfPair_of_isSplitTorus hi.isSplitSubtorus.1).bijective_left.surjective ℓ
  exact Idempotence.continuous_pair_height hi hK hρ ξ

/-- `x ↦ τ̂_{P_1}^{P_2}(H_0(x) − T)` is measurable. -/
theorem measurable_tauHat_relative (J₁ : Set Roots) {J₂ : Set Roots} (hJ₂ : J₂ ⊆ Δ) (Tp : V T) :
    Measurable fun g => (ArthurRelative.tauHat hG hi ν D J₁ J₂ (height hi hK hρ g - Tp) : ℂ) := by
  classical
  simp only [ArthurRelative.tauHat_eq hG hi D J₁ hJ₂, Int.cast_ite, Int.cast_one, Int.cast_zero]
  apply Measurable.ite _ measurable_const measurable_const
  have hI : (J₂ \ J₁).Finite :=
    (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).subset (Set.sdiff_subset.trans hJ₂)
  have heq : {x : Points | ∀ a ∈ J₂ \ J₁,
      0 < ArthurRelative.weight hG hi ν D J₂ a (height hi hK hρ x - Tp)} =
      ⋂ a ∈ J₂ \ J₁, {x | 0 < ArthurRelative.weight hG hi ν D J₂ a (height hi hK hρ x - Tp)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  change MeasurableSet {x : Points | ∀ a ∈ J₂ \ J₁,
    0 < ArthurRelative.weight hG hi ν D J₂ a (height hi hK hρ x - Tp)}
  rw [heq]
  refine MeasurableSet.biInter hI.countable fun a _ => ?_
  have hc : Continuous fun x => ArthurRelative.weight hG hi ν D J₂ a (height hi hK hρ x - Tp) := by
    simp only [map_sub]
    exact (continuous_linear_height hi hK hρ _).sub continuous_const
  exact (isOpen_lt continuous_const hc).measurableSet

include hG hi hν in
omit [Mono i.hom.hom.left] in
/-- Constant terms along standard parabolic subgroups of measurable functions that are left
invariant under the rational points of the unipotent radical are measurable. -/
theorem measurable_constantTerm_of_invariant {J : Set Roots} (hJ : J ⊆ Δ) {φ : Points → ℂ}
    (hm : Measurable φ)
    (hinv : ∀ r ∈ rationalImage F (Standard.unipotentHom i ν J), ∀ g, φ (r * g) = φ g) :
    Measurable (constantTerm F i ν J φ) := by
  let j := Standard.unipotentHom i ν J
  let U := SubgroupFunctor.range j
  let N := AdelicSubgroupPoints.adelicPoints F G U
  let Γ := AdelicSubgroupPoints.rationalSubgroup F G U
  let Q := AdelicSubgroupPoints.RationalQuotient F G U
  have hN : IsClosed (N : Set Points) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : IsClosed (N : Set Points) := hN
  let : LocallyCompactSpace N := hN.locallyCompactSpace
  let : PolishSpace N := hN.polishSpace
  have hU := (Standard.parabolicStructure i ν hG hi hν J hJ).2.2.1.1
  let : CompactSpace Q := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F j
    hU.smooth hU.connectedSpace hU.isUnipotent
  let m := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G U
  let : IsProbabilityMeasure m :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U
  let k (z : Points) (n : N) := φ ((n : Points) * z)
  have hkm : Measurable (Function.uncurry k) :=
    hm.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
  have hki (z : Points) (r : N) (hr : r ∈ Γ) (n : N) : k z (r * n) = k z n := by
    have hrA : (r : Points) ∈ rationalImage F j := (mem_rationalSubgroup_range_iff j _).mp hr
    simpa only [k, Subgroup.coe_mul, mul_assoc] using hinv (r : Points) hrA ((n : Points) * z)
  have hkq := LeftCosetSpace.measurable_out_of_invariant_prod
    (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G U) k hkm hki
  exact (hkq.stronglyMeasurable.integral_prod_right' (ν := m)).measurable

include hν in
/-- The relative truncation of a measurable function that is left invariant under the rational
points of the unipotent radicals of the standard parabolics below `R` is measurable. -/
theorem measurable_relativeTruncation {SR : Finset Roots} (hSR : SR ⊆ simpleFinset ν hG hi)
    (Tp : V T) {φ : Points → ℂ} (hm : Measurable φ)
    (hinv : ∀ S ⊆ SR, ∀ r ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)), ∀ g,
      φ (r * g) = φ g) :
    Measurable (relativeTruncation hG hi D hK hρ SR Tp φ) := by
  classical
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSR hβ)
  unfold relativeTruncation
  apply Finset.measurable_fun_sum
  intro S hS
  have hS' := Finset.mem_powerset.mp hS
  have hJ : (S : Set Roots) ⊆ Δ := fun β hβ => hSRΔ (hS' hβ)
  apply measurable_const.mul
  apply Measurable.tsum
  intro c
  let r := (((Quotient.out c : parabolicRationalSubgroup F
    (Standard.parabolicHom i ν (SR : Set Roots))) : rationalSubgroup F G) : Points)
  have hg : Measurable (fun z : Points => r * z) := measurable_const_mul r
  exact ((measurable_constantTerm_of_invariant hG hi hν hJ hm (hinv S hS')).comp hg).mul
    ((measurable_tauHat_relative hG hi D hK hρ _ hSRΔ Tp).comp hg)

omit [LocallyOfFiniteType G.X.hom] in
/-- `x ↦ Γ'^P_R(H_0(x) − T, X)` is measurable. -/
theorem measurable_gammaPrime_height {SR SP : Finset Roots} (hRP : SR ⊆ SP)
    (hSP : SP ⊆ simpleFinset ν hG hi) (Tp X : V T) :
    Measurable fun g =>
      (ArthurRelative.gammaPrime hG hi ν D SR SP (height hi hK hρ g - Tp) X : ℂ) := by
  classical
  have hSP' : (SP : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSP hβ)
  simp only [ArthurRelative.gammaPrime_eq_prod hG hi D hRP hSP', Int.cast_prod, Int.cast_sub,
    Int.cast_ite, Int.cast_one, Int.cast_zero]
  apply Finset.measurable_prod
  intro α _
  have h1 := continuous_linear_height hi hK hρ
    ((eval T α).comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)))
  have h2 := continuous_linear_height hi hK hρ
    (ArthurRelative.weight hG hi ν D (SP : Set Roots) α)
  simp only [LinearMap.comp_apply] at h1
  refine (Measurable.ite ?_ measurable_const measurable_const).sub
    (Measurable.ite ?_ measurable_const measurable_const)
  · change MeasurableSet {x : Points | 0 < eval T α (ArthurRelative.levelProjection hG hi ν D
      (SR : Set Roots) (height hi hK hρ x - Tp))}
    simp only [map_sub]
    exact (isOpen_lt continuous_const (h1.sub continuous_const)).measurableSet
  · change MeasurableSet {x : Points | 0 < ArthurRelative.weight hG hi ν D (SP : Set Roots) α
      (height hi hK hρ x - Tp - X)}
    simp only [map_sub]
    exact (isOpen_lt continuous_const ((h2.sub continuous_const).sub continuous_const)).measurableSet

end Measurability

set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "M[" S "]" => (𝓕).M ((𝓕).finsetIndex S)
set_option quotPrecheck false in
local notation "ι[" S "]" => ((𝓕).l ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S))
local notation "Pᵣ[" J "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν J)
local notation "Std[" J "]" => Standard.parabolicHom i ν J

/-- **Levi representatives of `R(F) \ Q(F)`.** For `R ⊆ Q` there are norm-one rational points
`ρ_c ∈ M_Q(F)`, one for each coset `c ∈ R(F) \ Q(F)`, with `δ_c ρ_c^{-1} ∈ R(F)` for the chosen
representative `δ_c` of `c`, such that every `γ ∈ M_Q(F)` lies in exactly one coset
`(R ∩ M_Q)(F) ρ_c`. -/
theorem exists_leviCosetRepresentatives [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ]) :
    ∃ ρ : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set Roots) (SQ : Set Roots) →
        normOneSubgroup F M[SQ],
      (∀ c, ρ c ∈ rationalNormOneSubgroup F M[SQ]) ∧
      (∀ c, (((Quotient.out c : Pᵣ[(SQ : Set Roots)]) : rationalSubgroup F G) : Points) *
          (map F M[SQ] G ι[SQ] (ρ c : AdelicGroupPoints F M[SQ]))⁻¹ ∈
            rationalImage F Std[(SR : Set Roots)]) ∧
      (∀ gm ∈ rationalNormOneSubgroup F M[SQ], ∃! c, gm * (ρ c)⁻¹ ∈
        parabolicRationalNormOneSubgroup
          (((𝓕).intrinsicStandardFamily Q[SQ]).p ((𝓕).intrinsicStandardIndex Q[SQ] Q[SR] hle))) := by
  classical
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hQim := rationalImage_familyParabolic hG hi hν hSQ
  have hRim := rationalImage_familyParabolic hG hi hν hSR
  have hdec (c : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set Roots) (SQ : Set Roots)) :
      ∃ m : RationalGroupPoints F M[SQ],
        (((Quotient.out c : Pᵣ[(SQ : Set Roots)]) : rationalSubgroup F G) : Points) *
          (map F M[SQ] G ι[SQ] (rational F M[SQ] m))⁻¹ ∈ rationalImage F Std[(SR : Set Roots)] := by
    have hδ : (((Quotient.out c : Pᵣ[(SQ : Set Roots)]) : rationalSubgroup F G) : Points) ∈
        rationalImage F ((𝓕).p Q[SQ]) := by
      rw [hQim]
      exact (mem_parabolicRationalSubgroup_iff _).mp (Quotient.out c).2
    obtain ⟨m, n, hn, h⟩ := (𝓕).exists_rationalRadical_mul_levi Q[SQ] hδ
    refine ⟨m, ?_⟩
    rw [h, mul_inv_cancel_right, ← hRim]
    exact (𝓕).rationalImage_radical_le_of_le hle hn
  choose m hm using hdec
  refine ⟨fun c => rationalNormOne F M[SQ] (m c), fun c => ⟨m c, rfl⟩, fun c => hm c, ?_⟩
  have hΛR {x : normOneSubgroup F M[SQ]} (hx : x ∈ parabolicRationalNormOneSubgroup
      (((𝓕).intrinsicStandardFamily Q[SQ]).p ((𝓕).intrinsicStandardIndex Q[SQ] Q[SR] hle))) :
      map F M[SQ] G ι[SQ] (x : AdelicGroupPoints F M[SQ]) ∈ rationalImage F Std[(SR : Set Roots)] := by
    rw [← hRim]
    exact (𝓕).map_mem_rationalImage_of_mem_parabolicRationalNormOne hle hx
  have hrel (c : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set Roots) (SQ : Set Roots))
      (b : Pᵣ[(SQ : Set Roots)])
      (hb : ((b : rationalSubgroup F G) : Points) *
        ((((Quotient.out c : Pᵣ[(SQ : Set Roots)]) : rationalSubgroup F G) : Points))⁻¹ ∈
          rationalImage F Std[(SR : Set Roots)]) :
      c = Quotient.mk'' b := by
    refine (Quotient.out_eq c).symm.trans (Quotient.sound' ?_)
    rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf, mem_parabolicRationalSubgroup_iff]
    simpa using hb
  intro gm hgm
  obtain ⟨y, rfl⟩ := hgm
  have hyQ : map F M[SQ] G ι[SQ] (rational F M[SQ] y) ∈ rationalImage F Std[(SQ : Set Roots)] := by
    rw [← hQim]
    exact (𝓕).map_levi_mem_rationalImage Q[SQ] y
  let a : Pᵣ[(SQ : Set Roots)] :=
    ⟨⟨map F M[SQ] G ι[SQ] (rational F M[SQ] y), rationalImage_le_rationalSubgroup _ hyQ⟩,
      (mem_parabolicRationalSubgroup_iff _).mpr hyQ⟩
  refine ⟨Quotient.mk'' a, ?_, fun c hc => hrel c a ?_⟩
  · have hout := Quotient.mk_out (s := QuotientGroup.rightRel
      ((Pᵣ[(SR : Set Roots)]).subgroupOf (Pᵣ[(SQ : Set Roots)]))) a
    rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf,
      mem_parabolicRationalSubgroup_iff] at hout
    have h1 : map F M[SQ] G ι[SQ] (rational F M[SQ] y) *
        ((((Quotient.out (Quotient.mk'' a : RelativeCosets (F := F) (i := i) (ν := ν)
          (SR : Set Roots) (SQ : Set Roots)) : Pᵣ[(SQ : Set Roots)]) : rationalSubgroup F G) :
            Points))⁻¹ ∈ rationalImage F Std[(SR : Set Roots)] := by
      simpa [a] using hout
    have h2 := Subgroup.mul_mem _ h1 (hm (Quotient.mk'' a))
    rw [← mul_assoc, inv_mul_cancel_right] at h2
    have hmem : rationalNormOne F M[SQ] (y * (m (Quotient.mk'' a))⁻¹) ∈
        parabolicRationalNormOneSubgroup (((𝓕).intrinsicStandardFamily Q[SQ]).p
          ((𝓕).intrinsicStandardIndex Q[SQ] Q[SR] hle)) := by
      apply (𝓕).rationalNormOne_mem_of_map_mem hle
      rw [hRim, map_mul, map_inv, map_mul, map_inv]
      exact h2
    rw [map_mul, map_inv] at hmem
    exact hmem
  · have h1 := hΛR hc
    have h2 := Subgroup.inv_mem _ (hm c)
    have h3 := Subgroup.mul_mem _ h1 h2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_rev, inv_inv] at h3
    simpa [a, mul_assoc] using h3

/-- Left invariance under `U_Q(𝔸) M_Q(F)` gives left invariance under the rational points of the
standard parabolic subgroups `P ⊆ Q` and of their unipotent radicals. -/
theorem rationalParabolic_invariant_of_parabolicQuotient [IsAffine G.X.left] {SQ S : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hS : S ⊆ SQ) {φ : Points → ℂ}
    (hinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ) :
    (∀ r ∈ rationalImage F Std[(S : Set Roots)], ∀ x, φ (r * x) = φ x) ∧
      (∀ r ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)), ∀ x,
        φ (r * x) = φ x) := by
  have hSs : S ⊆ simpleFinset ν hG hi := hS.trans hSQ
  have hle : Q[S] ≤ Q[SQ] := by
    change (S : Set Roots) ∩ Δ ⊆ (SQ : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hS)
  have h1 : ∀ r ∈ rationalImage F Std[(S : Set Roots)], ∀ x, φ (r * x) = φ x := by
    intro r hr x
    rw [← rationalImage_familyParabolic hG hi hν hSs] at hr
    exact hinv r ((𝓕).rationalImage_le_parabolicQuotientSubgroup_of_le hle hr) x
  refine ⟨h1, fun r hr x => h1 r ?_ x⟩
  refine rationalImage_le_of_range_le _ _ ?_ hr
  rw [(Standard.isRepresentedBy_unipotentHom i ν _).2, (Standard.isRepresentedBy_parabolicHom i ν _).2]
  exact standardUnipotent_le_standardParabolic i ν _

include hν in
/-- The integrand `Λ^{T,R} φ(x) Γ'^Q_R(H_0(x) − T, X)` is left invariant under `R(F)` when `φ` is. -/
theorem relativeTruncation_mul_gammaPrime_rationalParabolic_mul {SR SQ : Finset Roots}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp X : V T) {φ : Points → ℂ}
    (hφ : ∀ r ∈ rationalImage F Std[(SR : Set Roots)], ∀ x, φ (r * x) = φ x)
    (r : Points) (hr : r ∈ rationalImage F Std[(SR : Set Roots)]) (x : Points) :
    relativeTruncation hG hi D hK hρ SR Tp φ (r * x) *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ (height hi hK hρ (r * x) - Tp) X : ℂ) =
      relativeTruncation hG hi D hK hρ SR Tp φ x *
        (ArthurRelative.gammaPrime hG hi ν D SR SQ (height hi hK hρ x - Tp) X : ℂ) := by
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQΔ (hRQ hβ)
  let a : rationalSubgroup F G := ⟨r, rationalImage_le_rationalSubgroup _ hr⟩
  have ha : a ∈ Pᵣ[(SR : Set Roots)] := (mem_parabolicRationalSubgroup_iff _).mpr hr
  have hφ' : ∀ b ∈ Pᵣ[(SR : Set Roots)], ∀ z, φ ((b : Points) * z) = φ z :=
    fun b hb z => hφ _ ((mem_parabolicRationalSubgroup_iff _).mp hb) z
  have h1 := relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hSRΔ hφ' ⟨a, ha⟩ x
  have h2 := gammaPrime_rationalParabolic_mul hG hi hν D hK hρ Tp hSQΔ X a ha x
  exact congrArg₂ (· * ·) h1 (congrArg _ h2)

set_option quotPrecheck false in
local notation "Λ[" SQ "," SR "," h "]" => parabolicRationalNormOneSubgroup
  (((𝓕).intrinsicStandardFamily ((𝓕).finsetIndex SQ)).p
    ((𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h))

/-- **Unfolding the Levi pairing of a sum over `R(F) \ Q(F)`.** Let `R ⊆ Q` be standard
parabolic subgroups, `μ_M` a left invariant measure on `M_Q(𝔸)¹`, `F'` a measurable function on
`G(𝔸)` left invariant under `R(F)`, `ψ` a measurable function left invariant under `Q(F)` and
`g ∈ G(𝔸)`. If `m ↦ F'(m g) conj(ψ(m g))` is integrable on `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`, then
`m ↦ (∑_{δ ∈ R(F) \ Q(F)} F'(δ m g)) conj(ψ(m g))` is integrable on `M_Q(F) \ M_Q(𝔸)¹` with the
same integral. -/
theorem integral_relativeCosets_unfold [IsAffine G.X.left] {SR SQ : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ])
    (μM : Measure (normOneSubgroup F M[SQ])) [μM.IsMulLeftInvariant]
    {Fp ψ : Points → ℂ} (hFm : Measurable Fp) (hψm : Measurable ψ)
    (hFR : ∀ r ∈ rationalImage F Std[(SR : Set Roots)], ∀ x, Fp (r * x) = Fp x)
    (hψQ : ∀ r ∈ rationalImage F Std[(SQ : Set Roots)], ∀ x, ψ (r * x) = ψ x) (g : Points)
    (hint : Integrable (fun x : LeftCosetSpace Λ[SQ, SR, hle] =>
        Fp (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g) *
          (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g)))
      (LeftCosetSpace.discreteQuotientMeasure Λ[SQ, SR, hle]
        (isDiscrete_parabolicRationalNormOneSubgroup _) μM)) :
    Integrable (fun q : NormOneRationalQuotient F M[SQ] =>
        (∑' c : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set Roots) (SQ : Set Roots),
          Fp ((((Quotient.out c : Pᵣ[(SQ : Set Roots)]) : rationalSubgroup F G) : Points) *
            (map F M[SQ] G ι[SQ] (q.out : normOneSubgroup F M[SQ]) * g))) *
          (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (q.out : normOneSubgroup F M[SQ]) * g)))
      (LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F M[SQ])
        (isDiscrete_rationalNormOneSubgroup F M[SQ]) μM) ∧
    ∫ q, (∑' c : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set Roots) (SQ : Set Roots),
          Fp ((((Quotient.out c : Pᵣ[(SQ : Set Roots)]) : rationalSubgroup F G) : Points) *
            (map F M[SQ] G ι[SQ] (q.out : normOneSubgroup F M[SQ]) * g))) *
          (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (q.out : normOneSubgroup F M[SQ]) * g))
        ∂(LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F M[SQ])
          (isDiscrete_rationalNormOneSubgroup F M[SQ]) μM) =
      ∫ x, Fp (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g) *
          (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (x.out : AdelicGroupPoints F M[SQ]) * g))
        ∂(LeftCosetSpace.discreteQuotientMeasure Λ[SQ, SR, hle]
          (isDiscrete_parabolicRationalNormOneSubgroup _) μM) := by
  classical
  obtain ⟨ρ, hρΓ, hρδ, hρ⟩ := exists_leviCosetRepresentatives hG hi hν hSQ hRQ hle
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hQim := rationalImage_familyParabolic hG hi hν hSQ
  have hRim := rationalImage_familyParabolic hG hi hν hSR
  have hcont : Continuous (fun x : normOneSubgroup F M[SQ] =>
      map F M[SQ] G ι[SQ] (x : AdelicGroupPoints F M[SQ]) * g) :=
    ((map F M[SQ] G ι[SQ]).continuous.comp continuous_subtype_val).mul continuous_const
  let f : normOneSubgroup F M[SQ] → ℂ := fun x =>
    Fp (map F M[SQ] G ι[SQ] (x : AdelicGroupPoints F M[SQ]) * g) *
      (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (x : AdelicGroupPoints F M[SQ]) * g))
  have hfm : Measurable f :=
    (hFm.comp hcont.measurable).mul (Complex.continuous_conj.measurable.comp (hψm.comp hcont.measurable))
  have hΛΓ : Λ[SQ, SR, hle] ≤ rationalNormOneSubgroup F M[SQ] := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, (mapNormOne_rationalNormOne F _ _ _ z).symm⟩
  have hιQ {x : normOneSubgroup F M[SQ]} (hx : x ∈ rationalNormOneSubgroup F M[SQ]) :
      map F M[SQ] G ι[SQ] (x : AdelicGroupPoints F M[SQ]) ∈
        rationalImage F Std[(SQ : Set Roots)] := by
    obtain ⟨y, rfl⟩ := hx
    rw [← hQim]
    exact (𝓕).map_levi_mem_rationalImage Q[SQ] y
  have hf : ∀ (l : Λ[SQ, SR, hle]) (x : normOneSubgroup F M[SQ]),
      f ((l : normOneSubgroup F M[SQ]) * x) = f x := by
    intro l x
    have hR : map F M[SQ] G ι[SQ] ((l : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ]) ∈
        rationalImage F Std[(SR : Set Roots)] := by
      rw [← hRim]
      exact (𝓕).map_mem_rationalImage_of_mem_parabolicRationalNormOne hle l.2
    have hQ := hιQ (hΛΓ l.2)
    simp only [f, Subgroup.coe_mul, map_mul, mul_assoc, hFR _ hR, hψQ _ hQ]
  let G₀ : normOneSubgroup F M[SQ] → ℂ := fun x =>
    (∑' c : RelativeCosets (F := F) (i := i) (ν := ν) (SR : Set Roots) (SQ : Set Roots),
      Fp ((((Quotient.out c : Pᵣ[(SQ : Set Roots)]) : rationalSubgroup F G) : Points) *
        (map F M[SQ] G ι[SQ] (x : AdelicGroupPoints F M[SQ]) * g))) *
      (starRingEnd ℂ) (ψ (map F M[SQ] G ι[SQ] (x : AdelicGroupPoints F M[SQ]) * g))
  have hG₀ : ∀ (gm : rationalNormOneSubgroup F M[SQ]) (x : normOneSubgroup F M[SQ]),
      G₀ ((gm : normOneSubgroup F M[SQ]) * x) = G₀ x := by
    intro gm x
    have hQ := hιQ gm.2
    let a : Pᵣ[(SQ : Set Roots)] :=
      ⟨⟨map F M[SQ] G ι[SQ] ((gm : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ]),
        rationalImage_le_rationalSubgroup _ hQ⟩, (mem_parabolicRationalSubgroup_iff _).mpr hQ⟩
    have hsum := tsum_nestedCosets_mul_right (Pᵣ[(SR : Set Roots)]) (Pᵣ[(SQ : Set Roots)]) a
      (fun z : rationalSubgroup F G =>
        Fp ((z : Points) * (map F M[SQ] G ι[SQ] (x : AdelicGroupPoints F M[SQ]) * g)))
      (fun b hb z => by
        simp only [Subgroup.coe_mul, mul_assoc]
        exact hFR _ ((mem_parabolicRationalSubgroup_iff _).mp hb) _)
    simp only [G₀, Subgroup.coe_mul, map_mul, mul_assoc, hψQ _ hQ]
    congr 1
    simpa only [Subgroup.coe_mul, mul_assoc] using hsum
  have hG₀f : ∀ x, G₀ x = ∑' c, f (ρ c * x) := by
    intro x
    simp only [G₀, f]
    rw [← tsum_mul_right]
    refine tsum_congr fun c => ?_
    have hQ := hιQ (hρΓ c)
    simp only [Subgroup.coe_mul, map_mul, mul_assoc, hψQ _ hQ]
    congr 1
    have h := hFR _ (hρδ c) (map F M[SQ] G ι[SQ] ((ρ c : normOneSubgroup F M[SQ]) :
      AdelicGroupPoints F M[SQ]) * (map F M[SQ] G ι[SQ] (x : AdelicGroupPoints F M[SQ]) * g))
    rw [← h, mul_assoc, inv_mul_cancel_left]
  exact EisensteinConstantTerm.unfold_discreteQuotientMeasure μM hΛΓ
    (isDiscrete_parabolicRationalNormOneSubgroup _) (isDiscrete_rationalNormOneSubgroup F M[SQ])
    ρ hρΓ hρ hfm hf hG₀ hG₀f hint

end Langlands.Global.ArthurTruncation
