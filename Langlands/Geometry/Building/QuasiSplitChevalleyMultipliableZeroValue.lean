import Langlands.Geometry.Building.QuasiSplitChevalleySimpleZeroValue
import Langlands.GroupScheme.Rational.CompatiblePinningSimpleRestriction
import Langlands.Geometry.Building.ChevalleyRootJumpsProof
import Langlands.GroupScheme.Examples.SU3RootJumpParity
import Langlands.GroupScheme.Rational.RootPartnerFields
import Langlands.Geometry.Building.ChevalleyValueLattices
import Langlands.GroupScheme.TernaryUpperUnipotent
import Langlands.GroupScheme.Rational.PartnerOrbitSpecialUnitary
import Langlands.GroupScheme.Rational.QuasiSplitPinningOrbitPairs
import Langlands.GroupScheme.Rational.A2OrbitDescent
import Langlands.GroupScheme.Reductive.TorusTransportPinning
import Langlands.GroupScheme.Rational.AdjacentSimpleRootSpecialLinearProof
import Langlands.GroupScheme.Reductive.SplitPinnedOppositeFactorPairs

/-! # Zero root values at multipliable simple roots of a compatible pinning -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.BruhatTits Langlands.FieldTheory

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A root of height one for a base is simple. -/
theorem base_mem_support_of_height_eq_one {J₀ M N : Type*} [Fintype J₀]
    [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing J₀ ℤ M N} (B : P.Base) {m : J₀} (h : B.height m = 1) : m ∈ B.support := by
  classical
  obtain ⟨f, hfs, hf | hf⟩ := B.exists_root_eq_sum_nat_or_neg m
  · have hz : P.root m = ∑ j ∈ B.support, ((f j : ℤ)) • P.root j := by
      rw [hf]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [natCast_zsmul]
    have hsum : ∑ j ∈ B.support, (f j : ℤ) = 1 := by
      rw [← RootPairing.Base.height_eq_sum hz, h]
    have hsumN : ∑ j ∈ B.support, f j = 1 := by exact_mod_cast hsum
    obtain ⟨j₀, hj₀, hfj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j ∈ B.support, f j ≠ 0)
    have hrest := Finset.add_sum_erase B.support f hj₀
    rw [hsumN] at hrest
    have hfj₀1 : f j₀ = 1 := by omega
    have hother : ∀ j ∈ B.support, j ≠ j₀ → f j = 0 := by
      intro j hj hne
      have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne, hj⟩)
      omega
    have hroot : P.root m = P.root j₀ := by
      rw [hf, Finset.sum_eq_single_of_mem j₀ hj₀ (fun j hj hne => by rw [hother j hj hne, zero_smul]),
        hfj₀1, one_smul]
    rw [P.root.injective hroot]
    exact hj₀
  · exfalso
    have hz : P.root m = ∑ j ∈ B.support, (-(f j : ℤ)) • P.root j := by
      rw [hf, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_smul, natCast_zsmul]
    have hsum := RootPairing.Base.height_eq_sum hz
    rw [h, Finset.sum_neg_distrib] at hsum
    have : (0 : ℤ) ≤ ∑ j ∈ B.support, (f j : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    omega


variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)

local notation "b" => algebraBaseMap k K

section QuadraticParameter

open Langlands.GroupScheme.SU3Root

variable {E L : Type u} [Field E] [Field L] [Algebra E L]
  [Algebra.IsQuadraticExtension E L] [Algebra.IsSeparable E L]

/-- **A unitary parameter of depth zero.** For a conjugation-invariant valuation of a separable
quadratic extension whose value lattices have the shape of the R2 cases of KP Fact 6.5.1(2)
and (3) (ramification index `e ∈ {1, 2}`), some rational parameter `(q₁, q₂)`,
`q₂ + q̄₂ = q₁ q̄₁`, has `ω(q₂) = 0`: the adjusted jump lattice `(step/2) ℤ` contains `-μ/2`. -/
theorem exists_parameter_second_eq_zero (ω : AddValuation L (WithTop ℝ)) (step : ℝ) (e : ℕ)
    (hstep : 0 < step) (he : e = 1 ∨ e = 2) (hinv : ∀ z, ω (conjugation E L z) = ω z)
    (hL : realValueSet ω = valueLattice step)
    (hE : quadraticBaseValueSet (E := E) ω = valueLattice ((e : ℝ) * step)) :
    ∃ p : rationalParameters E L, ω p.second = 0 := by
  have hjump := (quadraticChevalleyJumps E L ω step e hstep he hinv hL hE).1
  -- a trace-one element of maximal value
  obtain ⟨t, ht, hmax⟩ : ∃ t : L, t + conjugation E L t = 1 ∧
      ∀ y : L, y + conjugation E L y = 1 → ω y ≤ ω t := by
    let scaled := rescaleValuation ω step⁻¹ (inv_pos.mpr hstep)
    have hscaled_inv (z : L) : scaled (conjugation E L z) = scaled z := by
      change scaleTop _ (ω (conjugation E L z)) = scaleTop _ (ω z)
      rw [hinv]
    have hint (z : L) (hz : z ≠ 0) : ∃ n : ℤ, scaled z = ((n : ℝ) : WithTop ℝ) := by
      obtain ⟨r, hr⟩ := exists_omega_eq_coe ω hz
      have hmem : r ∈ realValueSet ω := ⟨z, hr⟩
      rw [hL] at hmem
      obtain ⟨n, rfl⟩ := hmem
      refine ⟨n, ?_⟩
      change scaleTop _ (ω z) = _
      rw [hr, scaleTop_coe, WithTop.coe_eq_coe, ← mul_left_comm, inv_mul_cancel₀ (ne_of_gt hstep),
        mul_one]
    obtain ⟨t, ht, hmax⟩ := exists_maximal_traceOne_of_integer_values scaled hscaled_inv hint
    exact ⟨t, ht, fun y hy => (scaleTop_strictMono (inv_pos.mpr hstep)).le_iff_le.mp (hmax y hy)⟩
  have ht0 : t ≠ 0 := by
    intro h
    simp [h] at ht
  obtain ⟨m, hm⟩ := exists_omega_eq_coe ω ht0
  have hmu : mu E L ω = m := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨t, ht, hm⟩, ?_⟩
    rintro r ⟨y, hy, hr⟩
    exact WithTop.coe_le_coe.mp (hr ▸ hm ▸ hmax y hy)
  have hmL : m ∈ valueLattice step := by
    rw [← hL]
    exact ⟨t, hm⟩
  obtain ⟨n, hn⟩ := hmL
  have hr : -(mu E L ω) / 2 ∈ valueLattice (step / 2) := ⟨-n, by
    rw [hmu, ← hn]
    push_cast
    ring⟩
  rw [← hjump] at hr
  obtain ⟨p, hp⟩ := hr
  refine ⟨p, ?_⟩
  rw [show -(mu E L ω) / 2 + mu E L ω / 2 = 0 by ring] at hp
  change halfTop (ω p.second) = _ at hp
  obtain ⟨q, hq⟩ := exists_omega_eq_coe ω (x := p.second) (by
    intro h0
    rw [h0, AddValuation.map_zero] at hp
    exact WithTop.top_ne_coe hp)
  rw [hq, halfTop_coe, WithTop.coe_eq_coe] at hp
  rw [hq]
  have : q = 0 := by linarith
  rw [this, WithTop.coe_zero]

end QuadraticParameter

section GaloisParameter

attribute [local instance] rootsGaloisAction

local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion

include hv in
/-- **A Galois-equivariant unitary parameter of depth zero.** Let `β` and `β'` be partner roots of
`T_K` with sum `mu`. There are elements `q₁, q₂` of the field of `β` with
`q₂ + σ q₂ = q₁ · σ q₁` for every Galois element `σ` moving `β` to `β'`, and `ω(q₂) = 0`. -/
theorem exists_galois_parameter_eq_zero [FiniteDimensional k K]
    (B : IntegerValuationBuildingData v G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)
    {β β' mu : roots (T := T_K) (G := (GroupScheme.baseChange b).obj G) j_K}
    (h : RootPartnerFields.IsRootPartner k K P.inclusion β β') (hmu : mu.val = β.val + β'.val) :
    ∃ q₁ q₂ : K, q₁ ∈ rootOrbitField k K P.inclusion β ∧ q₂ ∈ rootOrbitField k K P.inclusion β ∧
      (∀ σ : K ≃ₐ[k] K, σ • β = β' → q₂ + σ q₂ = q₁ * σ q₁) ∧
      henselianSeparableAddValuation v hH K q₂ = 0 := by
  classical
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  let : IsAffine P.torus.X.left := isAffine_of_isAffineHom P.torus.toGrp.X.hom
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hT : IsSplitTorus (T_K).toGrp := P.isSplitTorus_baseChange
  have hf : CommGroupScheme.groupHom (Additive.ofMul (torusCentralizerFactor B.i hj) :
      B.S ⟶ P.torus) ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hcent : (torusCentralizer (CommGroupScheme.groupHom (Additive.ofMul
      (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by rw [hf]; exact hj
  have hjK : IsClosedImmersion (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1
  have hne : ∀ g : roots (T := T_K) (G := (GroupScheme.baseChange b).obj G) j_K,
      CharacterAveraging.galoisOrbitSum k K P.torus g.val ≠ 0 := fun g =>
    galoisOrbitSum_ne_zero_of_restrict_ne_zero k K _ hS
      (root_restrict_ne_zero_of_torusCentralizer k K _ P.inclusion hS hT hcent g)
  have hle := RootPartnerFields.rootOrbitField_le k K hT hjK P.transportedRootDatum_isRootDatum
    hne h hmu
  let : Algebra (rootOrbitField k K P.inclusion mu) (rootOrbitField k K P.inclusion β) :=
    Langlands.Algebra.QuadraticFixedFields.nestedAlgebra _ _ hle
  have : IsScalarTower (rootOrbitField k K P.inclusion mu) (rootOrbitField k K P.inclusion β) K :=
    Langlands.Algebra.QuadraticFixedFields.nestedAlgebra_isScalarTower _ _ hle
  have := RootPartnerFields.isQuadraticExtension k K hT hjK P.transportedRootDatum_isRootDatum
    hne h hmu
  have : Algebra.IsSeparable (rootOrbitField k K P.inclusion mu) (rootOrbitField k K P.inclusion β) :=
    Langlands.Algebra.QuadraticFixedFields.isSeparable _ _
  have : IsScalarTower k (rootOrbitField k K P.inclusion mu) (rootOrbitField k K P.inclusion β) :=
    Langlands.Algebra.QuadraticFixedFields.isScalarTower_base _ _
  have : Algebra.IsSeparable k (rootOrbitField k K P.inclusion β) :=
    Algebra.isSeparable_tower_bot_of_isSeparable k (rootOrbitField k K P.inclusion β) K
  have : Algebra.IsSeparable k (rootOrbitField k K P.inclusion mu) :=
    Algebra.isSeparable_tower_bot_of_isSeparable k (rootOrbitField k K P.inclusion mu) K
  set ω := henselianSeparableAddValuation v hH (rootOrbitField k K P.inclusion β) with hω
  obtain ⟨e, he, hcE⟩ := exists_quadraticRootFieldRamificationIndex hv hH
    (rootOrbitField k K P.inclusion mu) (rootOrbitField k K P.inclusion β)
  have hspec := henselianValueStep_spec hv hH (rootOrbitField k K P.inclusion β)
  have hE : quadraticBaseValueSet (E := rootOrbitField k K P.inclusion mu) ω =
      valueLattice ((e : ℝ) * henselianValueStep hv hH (rootOrbitField k K P.inclusion β)) := by
    rw [quadraticBaseValueSet_eq hv hH, hcE]
  have hinv : ∀ z, ω (SU3Root.conjugation (rootOrbitField k K P.inclusion mu)
      (rootOrbitField k K P.inclusion β) z) = ω z := fun z =>
    henselianSeparableAddValuation_invariant v hH _
      ((SU3Root.conjugation (rootOrbitField k K P.inclusion mu)
        (rootOrbitField k K P.inclusion β)).restrictScalars k) z
  obtain ⟨p, hp⟩ := exists_parameter_second_eq_zero ω _ e hspec.1 he hinv hspec.2 hE
  refine ⟨(p.first : K), (p.second : K), p.first.2, p.second.2, fun σ hσ => ?_, ?_⟩
  · have heq := congrArg (fun x : rootOrbitField k K P.inclusion β => (x : K)) p.equation
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul] at heq
    change (p.second : K) + ((SU3Root.conjugation _ _ p.second : rootOrbitField k K P.inclusion β) : K) =
      (p.first : K) * ((SU3Root.conjugation _ _ p.first : rootOrbitField k K P.inclusion β) : K) at heq
    rw [RootPartnerFields.conjugation_apply k K hT hjK P.transportedRootDatum_isRootDatum hne h hmu hσ,
      RootPartnerFields.conjugation_apply k K hT hjK P.transportedRootDatum_isRootDatum hne h hmu hσ]
      at heq
    exact heq
  · rw [← hp, hω]
    exact henselianSeparableAddValuation_algHom v hH K (rootOrbitField k K P.inclusion β).val
      p.second

end GaloisParameter

section PairTernary

open Langlands.GroupScheme.SpecialLinear.TernaryPresentation
open Langlands.GroupScheme.SpecialLinear.BinaryPresentation

variable {F : Type u} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {p : SplitPinning H} (hAdj : AdjacentSimpleRootSpecialLinearStatement.{u})
  (x : p.NormalizedSimpleRootParametrizations) {e₁ e₂ : p.base.support}
  (hab : p.rootDatum.pairing e₁ e₂ = -1) (hba : p.rootDatum.pairing e₂ e₁ = -1)

include hab hba in
/-- **The ternary homomorphism of an adjacent pair on upper unipotent matrices.** It is
`x_{e₁}(s) · [x_{e₂}(1), x_{e₁}(-(z - s y))] · x_{e₂}(y)`. -/
theorem pairSL3_upperTernary (s z y : F) :
    SplitPinning.pairSL3 hAdj x e₁ e₂ (upperTernary s z y) =
      (x e₁).toRootParametrization.rationalPoint s *
        ((x e₂).toRootParametrization.rationalPoint 1 *
          (x e₁).toRootParametrization.rationalPoint (-(z - s * y)) *
          ((x e₂).toRootParametrization.rationalPoint 1)⁻¹ *
          ((x e₁).toRootParametrization.rationalPoint (-(z - s * y)))⁻¹) *
        (x e₂).toRootParametrization.rationalPoint y := by
  rw [upperTernary_eq_mul, upperTernary_corner]
  simp only [map_mul, map_inv, SplitPinning.pairSL3_left hAdj x hab hba,
    SplitPinning.pairSL3_right hAdj x hab hba, SplitPinning.rootSL2_upper,
    SplitPinning.rankData_xp]

end PairTernary

section BaseFixed

open Langlands.GroupScheme.SpecialLinear.TernaryPresentation

omit [IsGalois k K] in
/-- The Galois action on the simple roots of a compatible pinning preserves pairings. -/
theorem pairing_action_action [FiniteDimensional k K] [LocallyOfFiniteType G.X.hom]
    (σ : K ≃ₐ[k] K) (e₁ e₂ : P.pinning.base.support) :
    P.pinning.rootDatum.pairing (P.action σ e₁ : P.pinning.rootIndex) (P.action σ e₂) =
      P.pinning.rootDatum.pairing e₁ e₂ := by
  have hjK : IsClosedImmersion ((GroupScheme.baseChange b).map P.inclusion).hom.hom.left :=
    P.isMaximalTorus_baseChange.2.1
  have h := IsRootDatumOf.galoisRootIndexEquiv_pairing k K P.inclusion P.isSplitTorus_baseChange
    hjK P.transportedRootDatum_isRootDatum σ (e₁ : P.pinning.rootIndex) e₂
  change P.transportedRootDatum.pairing (P.rootIndexAction σ e₁) (P.rootIndexAction σ e₂) =
    P.transportedRootDatum.pairing _ _ at h
  rw [P.rootIndexAction_simple, P.rootIndexAction_simple] at h
  simpa only [GaloisCompatiblePinningData.transportedRootDatum,
    torusTransportRootDatum_pairing_indices] using h

omit [IsGalois k K] in
/-- **Galois fixedness of the base element.** Let `A`, `B` be adjacent simple roots and
`q₁, q₂, σ₀` satisfy `q₂ + σ₀ q₂ = q₁ σ₀ q₁`. Suppose a Galois element `g` either fixes `A`,
`B` and the three entries `q₁`, `q₂`, `σ₀ q₁`, or swaps `A` and `B` with
`g q₁ = σ₀ q₁`, `g q₂ = σ₀ q₂` and `g (σ₀ q₁) = q₁`. Then it fixes the value of the ternary
homomorphism of `(A, B)` at `upperTernary q₁ q₂ (σ₀ q₁)`. -/
theorem rationalConjugate_pairSL3_upperTernary [FiniteDimensional k K] [LocallyOfFiniteType G.X.hom]
    (hAdj : AdjacentSimpleRootSpecialLinearStatement.{u})
    {A B : P.pinning.base.support}
    (hab : P.pinning.rootDatum.pairing A B = -1) (hba : P.pinning.rootDatum.pairing B A = -1)
    (q₁ q₂ : K) (σ₀ : K ≃ₐ[k] K) (hH : q₂ + σ₀ q₂ = q₁ * σ₀ q₁) (g : K ≃ₐ[k] K)
    (hg : (P.action g A = A ∧ P.action g B = B ∧ g q₁ = q₁ ∧ g q₂ = q₂ ∧ g (σ₀ q₁) = σ₀ q₁) ∨
      (P.action g A = B ∧ P.action g B = A ∧ g q₁ = σ₀ q₁ ∧ g q₂ = σ₀ q₂ ∧ g (σ₀ q₁) = q₁)) :
    rationalConjugate k K G g
        (SplitPinning.pairSL3 hAdj P.rootMaps A B (upperTernary q₁ q₂ (σ₀ q₁))) =
      SplitPinning.pairSL3 hAdj P.rootMaps A B (upperTernary q₁ q₂ (σ₀ q₁)) := by
  rw [SplitPinning.pairSL3_rationalConjugate k K P.inclusion hAdj P.pinning P.torusIso
    P.inclusion_eq P.rootMaps P.rootMaps_compatible P.action_root
    (fun σ e₁ e₂ => pairing_action_action P σ e₁ e₂) g hab hba, map_upperTernary]
  rcases hg with ⟨hA, hB, h1, h2, h3⟩ | ⟨hA, hB, h1, h2, h3⟩
  · change SplitPinning.pairSL3 hAdj P.rootMaps (P.action g A) (P.action g B)
      (upperTernary (g q₁) (g q₂) (g (σ₀ q₁))) = _
    rw [hA, hB, h1, h2, h3]
  · change SplitPinning.pairSL3 hAdj P.rootMaps (P.action g A) (P.action g B)
      (upperTernary (g q₁) (g q₂) (g (σ₀ q₁))) = _
    rw [hA, hB, h1, h2, h3, SplitPinning.pairSL3_swap hAdj P.rootMaps hab hba,
      MonoidHom.comp_apply, outer_upperTernary]
    congr 2
    linear_combination -hH

end BaseFixed

section TripleValue

open Langlands.LinearAlgebra.RationalSpan TensorProduct

local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion

private instance : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance : Mono (j_K).hom.hom.left := by
  let : IsClosedImmersion (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1
  infer_instance

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} (t : S ⟶ P.torus)

local notation "t_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) t

/-- A piece family of the pinned roots, moved to the roots of the base-changed torus. -/
abbrev transportPieceFamily {a : characterLattice ((CommGroupScheme.baseChange b).obj S)}
    (F : PieceFamily (P.restrictMap t) P.pinning.rootDatum a) :
    PieceFamily t_K P.transportedRootDatum a where
  r := F.r
  lp := F.lp
  lq := F.lq
  lm := F.lm
  piece l := by
    obtain ⟨h1, h2, h3, h4⟩ := F.piece l
    refine ⟨?_, ?_, h3, ?_⟩
    · rw [← P.restrictMap_comp_root]; exact h1
    · rw [← P.restrictMap_comp_root]; exact h2
    · rw [P.transportedRootDatum_root, P.transportedRootDatum_root, P.transportedRootDatum_root,
        h4, map_add]
  disjoint := F.disjoint
  lm_injective := F.lm_injective
  cover_a i hi := F.cover_a i (by rw [P.restrictMap_comp_root]; exact hi)
  cover_two i hi := F.cover_two i (by rw [P.restrictMap_comp_root]; exact hi)

include hv in
/-- **The value of a product of piece triples at the Chevalley origin.** -/
theorem torusRestricted_tripleProd_eq_zero [FiniteDimensional k K]
    [Smooth ((GroupScheme.baseChange b).obj G).X.hom]
    (hE : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K)
    (hSK : IsSplitTorus ((CommGroupScheme.baseChange b).obj S).toGrp)
    {a : characterLattice ((CommGroupScheme.baseChange b).obj S)} (ha0 : a ≠ 0)
    (haK : a ∈ relativeRoots (CommGroupScheme.groupHom t_K ≫ j_K))
    (hline : RestrictsToMultipliableLine (P.restrictMap t) P.pinning.rootDatum a)
    (F : PieceFamily (P.restrictMap t) P.pinning.rootDatum a) (hr : 0 < F.r)
    (x z y : Fin F.r → rationalPoints ((GroupScheme.baseChange b).obj G))
    (hx : ∀ l, x l ∈ rootGroupPoints j_K (P.transportedRootDatum.root (F.lq l)))
    (hz : ∀ l, z l ∈ rootGroupPoints j_K (P.transportedRootDatum.root (F.lm l)))
    (hy : ∀ l, y l ∈ rootGroupPoints j_K (P.transportedRootDatum.root (F.lp l)))
    (hxv : ∀ l, (0 : WithTop ℝ) ≤
      (henselianSplitChevalleyOrigin hv hH P).val (P.transportedRootDatum.root (F.lq l)) (x l))
    (hzv : ∀ l,
      (henselianSplitChevalleyOrigin hv hH P).val (P.transportedRootDatum.root (F.lm l)) (z l) = 0)
    (hyv : ∀ l, (0 : WithTop ℝ) ≤
      (henselianSplitChevalleyOrigin hv hH P).val (P.transportedRootDatum.root (F.lp l)) (y l)) :
    torusRestrictedRootFunctionFamily (S := (CommGroupScheme.baseChange b).obj S) (T := T_K)
      hSK P.isSplitTorus_baseChange hE (henselianSplitChevalleyOrigin hv hH P).isValuation t_K a
      (F.tripleProd x z y) = 0 := by
  classical
  let : P.pinning.rootDatum.IsReduced := P.pinning.isReduced
  let : P.transportedRootDatum.IsReduced := torusTransportRootDatum_isReduced _ _
  have hT := P.isSplitTorus_baseChange
  have : HasUniqueDiv (ℚ ⊗[ℤ] characterLattice T_K) := HasUniqueDiv.of_module_rat _
  have : HasUniqueDiv (characterLattice T_K) :=
    Function.Injective.hasUniqueDiv toRat hT.character_toRat_injective
  have ha : ∀ n m : ℕ, n • a = m • a → n = m := fun n m h => by
    have : HasUniqueDiv (ℚ ⊗[ℤ] characterLattice ((CommGroupScheme.baseChange b).obj S)) :=
      HasUniqueDiv.of_module_rat _
    have : HasUniqueDiv (characterLattice ((CommGroupScheme.baseChange b).obj S)) :=
      Function.Injective.hasUniqueDiv toRat hSK.character_toRat_injective
    have h' : ((n : ℤ) • a) = ((m : ℤ) • a) := by
      rw [natCast_zsmul, natCast_zsmul]
      exact h
    exact_mod_cast smul_left_injective ℤ ha0 h'
  have hline' : RestrictsToMultipliableLine t_K P.transportedRootDatum a := by
    intro l n hl
    exact hline l n (by rw [P.restrictMap_comp_root]; exact hl)
  have hinj : Function.Injective (transportPieceFamily P t F).enum :=
    PieceFamily.enum_injective (transportPieceFamily P t F) ha
  have hrange := PieceFamily.range_enum (S := (CommGroupScheme.baseChange b).obj S) (T := T_K)
    (f := t_K) (P := P.transportedRootDatum) (a := a) (transportPieceFamily P t F) j_K
    P.transportedRootDatum_isRootDatum hline' ha
  have h := PieceFamily.tripleProd_value (S := (CommGroupScheme.baseChange b).obj S) (T := T_K)
    (G := (GroupScheme.baseChange b).obj G) (f := t_K) (P := P.transportedRootDatum) (a := a)
    (j := j_K) (F := transportPieceFamily P t F) hSK hT hE
    (φ := (henselianSplitChevalleyOrigin hv hH P).val)
    (henselianSplitChevalleyOrigin hv hH P).isValuation haK hinj hrange hr
    (x := x) (z := z) (y := y) hx hz hy 0
    (fun l => by rw [mul_zero, WithTop.coe_zero]; exact hzv l)
    (fun l => by rw [WithTop.coe_zero]; exact hxv l) (fun l => by rw [WithTop.coe_zero]; exact hyv l)
  rw [WithTop.coe_zero] at h
  exact h

end TripleValue

namespace IntegerValuationBuildingData

variable [FiniteDimensional k K] (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)

local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "s_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion

attribute [local instance] rootsGaloisAction

include hjc in
/-- **The two simple roots of a multipliable simple restriction.** If a simple root of the
pinning restricts to `a` and `2a` is a relative root, there are two distinct simple roots
restricting to `a` whose sum is a root. -/
theorem exists_multipliable_simple_pair
    (α₀ : P.pinning.base.support) (a : characterLattice B.S)
    (hα₀ : P.restrictMap s ≫ P.pinning.rootDatum.root α₀ = characterLattice.baseChange b B.S a)
    (h2 : 2 • a ∈ relativeRoots B.i) :
    ∃ (pA pB : P.pinning.base.support) (m₀ : P.pinning.rootIndex),
      P.pinning.rootDatum.root m₀ =
        P.pinning.rootDatum.root (pA : P.pinning.rootIndex) +
          P.pinning.rootDatum.root (pB : P.pinning.rootIndex) ∧ pA ≠ pB ∧
      P.restrictMap s ≫ P.pinning.rootDatum.root pA = characterLattice.baseChange b B.S a ∧
      P.restrictMap s ≫ P.pinning.rootDatum.root pB = characterLattice.baseChange b B.S a := by
  classical
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  let : Fintype P.pinning.rootIndex := Fintype.ofFinite _
  let : P.pinning.rootDatum.IsReduced := P.pinning.isReduced
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hT : IsSplitTorus ((CommGroupScheme.baseChange b).obj P.torus).toGrp :=
    P.isSplitTorus_baseChange
  have hf : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by rw [hf]; exact hj
  have hmax : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [hf]; exact B.isMaximalSplitTorus
  have hR : HasRelativeRootSystem B.i :=
    relativeRootSystem k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  have hinjK := (characterLattice.baseChangeEquiv b B.S hS).injective
  have hlarge : IsLargestSplitSubtorus (CommGroupScheme.groupHom s) :=
    (hmax.of_comp hjc).isLargestSplitSubtorus
  obtain ⟨ξ, hξ⟩ := P.exists_adaptedCocharacter s hlarge
  set n := Fintype.card (K ≃ₐ[k] K) with hn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast Fintype.card_pos
  -- lifts and restrictions
  have hlift : ∀ c ∈ relativeRoots B.i, ∃ r : P.pinning.rootIndex,
      P.restrictMap s ≫ P.pinning.rootDatum.root r = characterLattice.baseChange b B.S c := by
    intro c hc
    rw [← hf] at hc
    obtain ⟨-, β, hβ, hβc⟩ :=
      (mem_roots_iff_exists_splittingField_restriction (K := K) hS hT s P.inclusion c).mp hc
    have hβ' : β ∈ Set.range P.transportedRootDatum.root := by
      rw [P.transportedRootDatum_isRootDatum.2.1]
      exact hβ
    obtain ⟨r, rfl⟩ := hβ'
    exact ⟨r, by rw [P.restrictMap_comp_root]; exact hβc⟩
  have hrestrict : ∀ r : P.pinning.rootIndex, ∃ c : characterLattice B.S, c ∈ relativeRoots B.i ∧
      P.restrictMap s ≫ P.pinning.rootDatum.root r = characterLattice.baseChange b B.S c := by
    intro r
    obtain ⟨c, hc, hcr⟩ := P.exists_relativeRoot_restrict s hS hT hcent r
    exact ⟨c, hf ▸ hc, hcr⟩
  have hpairα : latticePairing B.S a ξ = n * 2 := by
    rw [hξ a α₀ hα₀, RootPairing.Base.height_one_of_mem_support α₀.2, mul_one]
  -- the lift of `2a` has height two
  obtain ⟨r₂, hr₂⟩ := hlift (2 • a) h2
  have hr₂h : P.pinning.base.height r₂ = 2 := by
    have h1 := hξ (2 • a) r₂ (by rw [hr₂])
    rw [map_nsmul, LinearMap.smul_apply, hpairα] at h1
    have : (n : ℤ) * (2 * P.pinning.base.height r₂) = n * 4 := by rw [← h1]; ring
    have := mul_left_cancel₀ hn0.ne' this
    omega
  have hr₂pos : P.pinning.base.IsPos r₂ := (RootPairing.Base.isPos_iff _).2 (by omega)
  obtain ⟨j, hj', hjpos⟩ := hr₂pos.exists_mem_support_pos_pairingIn
  rw [P.pinning.rootDatum.zero_lt_pairingIn_iff'] at hjpos
  have hr₂j : r₂ ≠ j := by
    intro h
    rw [h, RootPairing.Base.height_one_of_mem_support hj'] at hr₂h
    omega
  obtain ⟨m, hm⟩ := P.pinning.rootDatum.root_sub_root_mem_of_pairingIn_pos hjpos hr₂j
  have hmh : P.pinning.base.height m = 1 := by
    rw [P.pinning.base.height_sub hm, RootPairing.Base.height_one_of_mem_support hj', hr₂h]
    norm_num
  have hm' : m ∈ P.pinning.base.support := base_mem_support_of_height_eq_one _ hmh
  -- restrictions of `m` and `j` both equal `a`
  obtain ⟨c, hc, hcr⟩ := hrestrict m
  obtain ⟨d, hd, hdr⟩ := hrestrict j
  have hcd : c + d = 2 • a := hinjK (by
    rw [characterLattice.baseChangeEquiv_apply, characterLattice.baseChangeEquiv_apply, map_add,
      ← hcr, ← hdr, ← Preadditive.comp_add, ← hr₂, hm, sub_add_cancel])
  -- the generic cocharacter and simple relative roots
  have hgen : IsGenericCocharacter B.i ξ := by
    intro e he
    obtain ⟨r, hr⟩ := hlift e he
    rw [hξ e r hr]
    have := P.pinning.base.height_ne_zero r
    exact mul_ne_zero hn0.ne' (mul_ne_zero two_ne_zero this)
  have hsimple : ∀ e ∈ relativeRoots B.i, latticePairing B.S e ξ = n * 2 →
      e ∈ simpleRelativeRoots B.i ξ := by
    intro e he hpe
    refine ⟨⟨he, by rw [hpe]; positivity⟩, ?_⟩
    rintro ⟨e₁, ⟨he₁, hp₁⟩, e₂, ⟨he₂, hp₂⟩, rfl⟩
    obtain ⟨t₁, ht₁⟩ := hlift e₁ he₁
    obtain ⟨t₂, ht₂⟩ := hlift e₂ he₂
    rw [hξ e₁ t₁ ht₁] at hp₁
    rw [hξ e₂ t₂ ht₂] at hp₂
    rw [map_add, LinearMap.add_apply, hξ e₁ t₁ ht₁, hξ e₂ t₂ ht₂] at hpe
    have h1 : 0 < 2 * P.pinning.base.height t₁ := (mul_pos_iff_of_pos_left hn0).mp hp₁
    have h2' : 0 < 2 * P.pinning.base.height t₂ := (mul_pos_iff_of_pos_left hn0).mp hp₂
    have h3 : 2 * P.pinning.base.height t₁ + 2 * P.pinning.base.height t₂ = 2 :=
      mul_left_cancel₀ hn0.ne' (by rw [mul_add]; exact hpe)
    omega
  have hcs : c ∈ simpleRelativeRoots B.i ξ := hsimple c hc (by
    rw [hξ c m hcr, hmh, mul_one])
  have hds : d ∈ simpleRelativeRoots B.i ξ := hsimple d hd (by
    rw [hξ d j hdr, RootPairing.Base.height_one_of_mem_support hj', mul_one])
  have has : a ∈ simpleRelativeRoots B.i ξ := hsimple a
    (by
      obtain ⟨c', hc', hc'r⟩ := hrestrict α₀
      have : c' = a := hinjK (by
        rw [characterLattice.baseChangeEquiv_apply, characterLattice.baseChangeEquiv_apply, ← hc'r,
          hα₀])
      exact this ▸ hc') hpairα
  have hca : c = a ∧ d = a := by
    have hlin := hR.linearIndependent_simpleRelativeRoots B.i ξ hS hgen
    have hΔfin : (simpleRelativeRoots B.i ξ).Finite :=
      ((hS.finite_relativeRoots B.i).subset (positiveRelativeRoots_subset_relativeRoots B.i ξ)).subset
        (simpleRelativeRoots_subset_positive B.i ξ)
    let : Fintype (simpleRelativeRoots B.i ξ) := hΔfin.fintype
    by_contra hne
    have hne' : c ≠ a ∧ d ≠ a := by
      constructor
      · intro hca'
        apply hne
        refine ⟨hca', ?_⟩
        rw [hca', two_nsmul] at hcd
        exact add_left_cancel hcd
      · intro hda'
        apply hne
        refine ⟨?_, hda'⟩
        rw [hda', two_nsmul] at hcd
        exact add_right_cancel hcd
    have hsingle : ∀ (e : characterLattice B.S) (he : e ∈ simpleRelativeRoots B.i ξ) (q : ℚ),
        ∑ x : simpleRelativeRoots B.i ξ,
          (if (x : characterLattice B.S) = e then q else 0) •
            Langlands.LinearAlgebra.RationalSpan.toRat (x : characterLattice B.S) =
          q • Langlands.LinearAlgebra.RationalSpan.toRat e := by
      intro e he q
      rw [Finset.sum_eq_single ⟨e, he⟩ (fun x _ hx => by
        rw [ite_eq_right_iff.mpr (fun h => absurd (Subtype.ext h) hx), zero_smul])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have hzero := Fintype.linearIndependent_iff.mp hlin
      (fun x => (if (x : characterLattice B.S) = a then (2 : ℚ) else 0) -
        (if (x : characterLattice B.S) = c then 1 else 0) -
        (if (x : characterLattice B.S) = d then 1 else 0)) (by
          have h1 : Langlands.LinearAlgebra.RationalSpan.toRat (2 • a - c - d) = 0 := by
            rw [← hcd, sub_sub, sub_self, map_zero]
          simp only [sub_smul, Finset.sum_sub_distrib, hsingle a has, hsingle c hcs,
            hsingle d hds, one_smul]
          rw [map_sub, map_sub, map_nsmul] at h1
          rw [two_smul, ← two_nsmul]
          exact h1) ⟨a, has⟩
    simp only [Ne.symm hne'.1, Ne.symm hne'.2, ↓reduceIte] at hzero
    norm_num at hzero
  obtain ⟨hca, hda⟩ := hca
  refine ⟨⟨m, hm'⟩, ⟨j, hj'⟩, r₂, ?_, ?_, ?_, ?_⟩
  · rw [hm, sub_add_cancel]
  · intro h
    have h' : m = j := congrArg Subtype.val h
    have : Module.IsTorsionFree ℤ (characterLattice P.pinning.torus) :=
      (LinearMap.IsPerfPair.bijective_left P.pinning.rootDatum.toLinearMap).injective.moduleIsTorsionFree
        _ (fun r x => map_smul P.pinning.rootDatum.toLinearMap r x)
    have : HasUniqueDiv (characterLattice P.pinning.torus) :=
      Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    apply P.pinning.rootDatum.nsmul_notMem_range_root (n := 2) (i := j)
    refine ⟨r₂, ?_⟩
    have hr₂2 : P.pinning.rootDatum.root r₂ = P.pinning.rootDatum.root m + P.pinning.rootDatum.root j := by
      rw [hm, sub_add_cancel]
    rw [hr₂2, h', two_nsmul]
  · rw [hcr, hca]
  · rw [hdr, hda]

include hv in
/-- **Zero values at multipliable simple roots.** -/
theorem hasZeroRootValue_chevalleyPoint_of_simple_of_two_mem
    (α₀ : P.pinning.base.support) (a : characterLattice B.S)
    (hα₀ : P.restrictMap s ≫ P.pinning.rootDatum.root α₀ = characterLattice.baseChange b B.S a)
    (h2 : 2 • a ∈ relativeRoots B.i) :
    B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) a ∨
      B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) (2 • a) := by
  classical
  left
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  let : Smooth ((GroupScheme.baseChange b).obj G).X.hom := P.pinning.isConnectedReductive.smooth
  let : Mono P.pinning.inclusion.hom.hom.left := P.pinning.isMaximalTorus.2.1.mono
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hT : IsSplitTorus (T_K).toGrp := P.isSplitTorus_baseChange
  have hjK : IsClosedImmersion (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1
  have hf : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by rw [hf]; exact hj
  have hmax : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [hf]; exact B.isMaximalSplitTorus
  have : Mono (CommGroupScheme.groupHom s ≫ P.inclusion).hom.hom.left := by
    rw [hf]; infer_instance
  have hE : RelativeRoot.HasOppositeFactorPairs (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [hf]
    have hrank := rootRankOneFactorization k G B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus
    exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists
  have hinjK := (characterLattice.baseChangeEquiv b B.S hS).injective
  have ha : a ∈ relativeRoots B.i := by
    obtain ⟨c, hc, hcr⟩ := P.exists_relativeRoot_restrict s hS hT hcent α₀
    have : c = a := hinjK (by
      rw [characterLattice.baseChangeEquiv_apply, characterLattice.baseChangeEquiv_apply, ← hcr,
        hα₀])
    rw [hf] at hc
    exact this ▸ hc
  have ha0 : a ≠ 0 := ha.1
  -- the pair of simple roots and the merged roots
  obtain ⟨pA, pB, m₀, hm₀, hpq, hpA, hpB⟩ := exists_multipliable_simple_pair P B hj hjc α₀ a hα₀ h2
  have hline := P.restrictsToMultipliableLine s hS hT hcent hE a
  obtain ⟨M, hMab, -, hMx, -, -⟩ := P.exists_mergedPieces s hm₀ hS hpA hpB hpq hline
  have hM : ∀ c, (M c).a = P.pairA pA c ∧ (M c).b = P.pairB pB c :=
    fun c => ⟨(hMab c).1, (hMab c).2.1⟩
  set c₀ := P.basePair m₀ with hc₀
  set rA := P.pairB pB c₀ with hrA
  set rB := P.pairA pA c₀ with hrB
  obtain ⟨hneBA, hBA, hAB⟩ := P.pair_pairings s hm₀ hS hpA hpB hpq hline c₀
  have hresA := P.restrict_pairB s hS hpB c₀
  have hresB := P.restrict_pairA s hS hpA c₀
  -- the corresponding roots of the base-changed torus
  let βA : roots (T := T_K) (G := (GroupScheme.baseChange b).obj G) j_K :=
    ⟨P.transportedRootDatum.root rA, P.transportedRoot_mem_roots rA⟩
  let βB : roots (T := T_K) (G := (GroupScheme.baseChange b).obj G) j_K :=
    ⟨P.transportedRootDatum.root rB, P.transportedRoot_mem_roots rB⟩
  let βm : roots (T := T_K) (G := (GroupScheme.baseChange b).obj G) j_K :=
    ⟨P.transportedRootDatum.root c₀.1, P.transportedRoot_mem_roots c₀.1⟩
  have hsmul : ∀ (g : K ≃ₐ[k] K) (e₁ e₂ : P.pinning.base.support), P.action g e₁ = e₂ →
      g • (⟨P.transportedRootDatum.root e₁, P.transportedRoot_mem_roots e₁⟩ :
        roots (T := T_K) (G := (GroupScheme.baseChange b).obj G) j_K) =
        ⟨P.transportedRootDatum.root e₂, P.transportedRoot_mem_roots e₂⟩ := by
    intro g e₁ e₂ h
    apply Subtype.ext
    rw [rootsGaloisAction_coe, ← P.transportedRootDatum_action_root, h]
  have hmu : βm.val = βA.val + βB.val := by
    change P.transportedRootDatum.root c₀.1 = P.transportedRootDatum.root rA +
      P.transportedRootDatum.root rB
    rw [P.transportedRootDatum_root, P.transportedRootDatum_root, P.transportedRootDatum_root,
      P.root_pair hm₀ c₀, map_add, add_comm]
  obtain ⟨σ₀, hσ₀act⟩ := P.exists_action_eq_of_restrict_eq s hS hT hmax hjc hcent
    (r := (rB : P.pinning.rootIndex)) (a₀ := rA) (by rw [hresA, hresB])
  have hσ₀act' : P.action σ₀ rA = rB := Subtype.ext hσ₀act.symm
  have hσ₀ : σ₀ • βA = βB := hsmul σ₀ rA rB hσ₀act'
  have hpartner : RootPartnerFields.IsRootPartner k K P.inclusion βA βB := by
    refine ⟨⟨σ₀, hσ₀⟩, fun h => hneBA (Subtype.ext ?_), ?_⟩
    · exact P.transportedRootDatum.root.injective (congrArg Subtype.val h)
    · rw [← hmu]
      exact βm.property
  obtain ⟨q₁, q₂, hq₁, hq₂, hHq, hω0⟩ :=
    exists_galois_parameter_eq_zero hv hH P B hj hjc hpartner hmu
  -- Galois elements agreeing on `βA` agree on its field
  have hfieldA : ∀ τ τ' : K ≃ₐ[k] K, τ • βA = τ' • βA →
      ∀ q ∈ rootOrbitField k K P.inclusion βA, τ q = τ' q := by
    intro τ τ' h q hq
    have h' : (τ'⁻¹ * τ) • βA = βA := by rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
    have h1 := (mem_rootOrbitField_iff k K P.inclusion βA q).mp hq (τ'⁻¹ * τ)
      (congrArg Subtype.val h')
    rw [AlgEquiv.mul_apply] at h1
    calc τ q = τ' (τ'⁻¹ (τ q)) := by
          rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      _ = τ' q := by rw [h1]
  -- the merged-root coordinate of the base element
  have hAdj := adjacentSimpleRootSpecialLinear.{u}
  obtain ⟨t₀, ht₀⟩ : ∃ t : K, t = -(q₂ - q₁ * σ₀ q₁) := ⟨_, rfl⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y : rationalPoints ((GroupScheme.baseChange b).obj G),
      y = (P.rootMaps rB).toRootParametrization.rationalPoint 1 *
        (P.rootMaps rA).toRootParametrization.rationalPoint t₀ *
        ((P.rootMaps rB).toRootParametrization.rationalPoint 1)⁻¹ *
        ((P.rootMaps rA).toRootParametrization.rationalPoint t₀)⁻¹ := ⟨_, rfl⟩
  have hEp := splitPinnedOppositeFactorPairs K ((GroupScheme.baseChange b).obj G) P.pinning
  have hneBA' : (rB : P.pinning.rootIndex) ≠ rA := fun h => hneBA (Subtype.ext h)
  have hy₀mem : y₀ ∈ rootGroupPoints P.pinning.inclusion (P.pinning.rootDatum.root c₀.1) := by
    rw [hy₀]
    exact piece_commutator_mem_pq P.pinning.inclusion P.pinning.isSplitTorus hEp
      P.pinning.isRootDatum hline hresB hresA hneBA' (P.root_pair hm₀ c₀)
      ((P.rootMaps rB).toRootParametrization.rationalPoint_mem 1)
      ((P.rootMaps rA).toRootParametrization.rationalPoint_mem t₀)
  obtain ⟨w, hw⟩ := SplitPinning.RootParametrization.exists_rationalPoint_eq (M c₀).xAlpha
    (g := y₀) (by rw [P.mergedAlpha_eq hm₀ M hM c₀]; exact hy₀mem)
  -- the base element is the image of an upper unipotent ternary matrix
  have h₀eq : P.pieceTriple pA pB M c₀ q₁ w (σ₀ q₁) =
      SplitPinning.pairSL3 hAdj P.rootMaps rA rB
        (SpecialLinear.TernaryPresentation.upperTernary q₁ q₂ (σ₀ q₁)) := by
    unfold GaloisCompatiblePinningData.pieceTriple GaloisCompatiblePinningData.simplePoint
    rw [hw, hy₀, ht₀]
    exact (pairSL3_upperTernary hAdj P.rootMaps hAB hBA q₁ q₂ (σ₀ q₁)).symm
  -- fixedness under the stabilizer of the base piece
  have hfix : ∀ g : K ≃ₐ[k] K, g • c₀ = c₀ →
      rationalConjugate k K G g (P.pieceTriple pA pB M c₀ q₁ w (σ₀ q₁)) =
        P.pieceTriple pA pB M c₀ q₁ w (σ₀ q₁) := by
    intro g hg
    rw [h₀eq]
    apply rationalConjugate_pairSL3_upperTernary P hAdj hAB hBA q₁ q₂ σ₀ (hHq σ₀ hσ₀) g
    have horient := P.pair_orient s hm₀ hS hpA hpB hpq hline g c₀
    rw [hg] at horient
    rcases horient with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hgA : g • βA = βA := hsmul g rA rA h2.symm
      have hgB : g • βB = βB := hsmul g rB rB h1.symm
      refine Or.inl ⟨h2.symm, h1.symm, ?_, ?_, ?_⟩
      · have := hfieldA g 1 (by rw [one_smul]; exact hgA) q₁ hq₁
        rwa [AlgEquiv.one_apply] at this
      · have := hfieldA g 1 (by rw [one_smul]; exact hgA) q₂ hq₂
        rwa [AlgEquiv.one_apply] at this
      · have := hfieldA (g * σ₀) σ₀ (by rw [mul_smul, hσ₀, hgB]) q₁ hq₁
        rwa [AlgEquiv.mul_apply] at this
    · have hgA : g • βA = βB := hsmul g rA rB h1.symm
      have hgB : g • βB = βA := hsmul g rB rA h2.symm
      refine Or.inr ⟨h1.symm, h2.symm, ?_, ?_, ?_⟩
      · exact hfieldA g σ₀ (by rw [hgA, hσ₀]) q₁ hq₁
      · exact hfieldA g σ₀ (by rw [hgA, hσ₀]) q₂ hq₂
      · have := hfieldA (g * σ₀) 1 (by rw [mul_smul, hσ₀, hgB, one_smul]) q₁ hq₁
        rwa [AlgEquiv.mul_apply, AlgEquiv.one_apply] at this
  -- descent to a rational point of `U_a`
  obtain ⟨X, hX, hXe⟩ := P.exists_rootGroupPoint_pieceTriple M hMx s hm₀ hS hpA hpB hpq hline hM
    hT hmax hjc hcent ha0 q₁ w (σ₀ q₁) hfix
  have hXB : X ∈ rootGroupPoints B.i a := by
    have key : ∀ {i i' : B.S.toGrp ⟶ G}, i = i' → ∀ {g : rationalPoints G},
        g ∈ rootGroupPoints i a → g ∈ rootGroupPoints i' a := by
      intro i i' h g hg
      subst h
      exact hg
    exact key hf hX
  refine ⟨X, hXB, ?_⟩
  -- the value at the Chevalley point
  have hEK : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K := by
    have hrank := rootRankOneFactorization K ((GroupScheme.baseChange b).obj G)
      P.pinning.isConnectedReductive T_K j_K
      (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
    exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists
  have hSK : IsSplitTorus ((CommGroupScheme.baseChange b).obj B.S).toGrp := hS.baseChange b
  have hval : (B.chevalleyPoint hv hH P hj hjc).val a X =
      torusFieldRestrictedRootFunctionFamily (G := G) (T := T_K) (j := j_K) hS hT hEK
        (henselianSplitChevalleyOrigin hv hH P).isValuation s_K a X := rfl
  rw [hval, torusFieldRestrictedRootFunctionFamily, RootFunctionFamily.fieldRestrict_apply, hXe]
  have haK0 : characterLattice.baseChange b B.S a ≠ 0 := by
    intro h
    apply ha0
    apply (characterLattice.baseChangeEquiv b B.S hS).map_eq_zero_iff.mp
    rw [characterLattice.baseChangeEquiv_apply, h]
  have hfactor : CommGroupScheme.groupHom s_K ≫ j_K =
      (GroupScheme.baseChange b).map (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [Functor.map_comp]
    rfl
  have haK : characterLattice.baseChange b B.S a ∈
      relativeRoots (CommGroupScheme.groupHom s_K ≫ j_K) := by
    rw [hfactor]
    exact (mem_roots_baseChange_iff (K := K) G B.S hS _ a).mpr (by rw [hf]; exact ha)
  -- memberships on the side of `T_K`
  have hsq : P.pinning.inclusion ≫ (Iso.refl ((GroupScheme.baseChange b).obj G)).hom =
      CommGroupScheme.groupHom P.torusIso.hom ≫ j_K := by
    rw [Iso.refl_hom, Category.comp_id, P.inclusion_eq]
  have hmemT : ∀ (r : P.pinning.rootIndex) (g : rationalPoints ((GroupScheme.baseChange b).obj G)),
      g ∈ rootGroupPoints P.pinning.inclusion (P.pinning.rootDatum.root r) →
        g ∈ rootGroupPoints j_K (P.transportedRootDatum.root r) := by
    intro r g hg
    have h := (rootGroupPoints_transport_iff P.torusIso (Iso.refl _) hsq
      (P.pinning.rootDatum.root r) g).mpr hg
    have hg' : rationalPoints.map (Iso.refl ((GroupScheme.baseChange b).obj G)).hom g = g := by
      rw [rationalPoints.map_apply, Iso.refl_hom]
      exact Category.comp_id _
    rw [hg'] at h
    rw [P.transportedRootDatum_root]
    exact h
  -- values of simple root points and Galois invariance
  have hsimpleval : ∀ (e : P.pinning.base.support) (x : K),
      (henselianSplitChevalleyOrigin hv hH P).val (P.transportedRootDatum.root e)
        ((P.rootMaps e).toRootParametrization.rationalPoint x) =
        henselianSeparableAddValuation v hH K x := by
    intro e x
    rw [P.transportedRootDatum_root]
    unfold henselianSplitChevalleyOrigin
    rw [GaloisCompatiblePinningData.chevalleyOrigin_value,
      SplitPinning.chevalleyApartmentOrigin_normalizedRootValue]
  have hinvo : ∀ (τ : K ≃ₐ[k] K) (χ : characterLattice T_K)
      (g : rationalPoints ((GroupScheme.baseChange b).obj G)),
      (henselianSplitChevalleyOrigin hv hH P).val
          (characterLattice.galoisRepresentation k K P.torus τ χ) (rationalConjugate k K G τ g) =
        (henselianSplitChevalleyOrigin hv hH P).val χ g := by
    intro τ χ g
    have h : RootFunctionFamily.galoisAction k K P.torus G τ
        (henselianSplitChevalleyOrigin hv hH P).val
          (characterLattice.galoisRepresentation k K P.torus τ χ) (rationalConjugate k K G τ g) =
        (henselianSplitChevalleyOrigin hv hH P).val
          (characterLattice.galoisRepresentation k K P.torus τ χ) (rationalConjugate k K G τ g) := by
      rw [galoisAction_henselianSplitChevalleyOrigin hv hH P τ]
    rw [RootFunctionFamily.galoisAction_apply, Representation.inv_self_apply,
      ← rationalConjugate_mul, inv_mul_cancel, rationalConjugate_one] at h
    exact h.symm
  have hωinv : ∀ (τ : K ≃ₐ[k] K) (x : K),
      henselianSeparableAddValuation v hH K (τ x) = henselianSeparableAddValuation v hH K x :=
    fun τ x => henselianSeparableAddValuation_invariant v hH K τ x
  -- `q₁` is integral
  have hq₁0 : (0 : WithTop ℝ) ≤ henselianSeparableAddValuation v hH K q₁ := by
    have h1 : henselianSeparableAddValuation v hH K (q₁ * σ₀ q₁) =
        henselianSeparableAddValuation v hH K q₁ + henselianSeparableAddValuation v hH K q₁ := by
      rw [AddValuation.map_mul, hωinv]
    have h2 : (0 : WithTop ℝ) ≤ henselianSeparableAddValuation v hH K (q₂ + σ₀ q₂) :=
      le_trans (le_min hω0.ge (by rw [hωinv, hω0])) (AddValuation.map_add _ _ _)
    rw [hHq σ₀ hσ₀, h1] at h2
    generalize henselianSeparableAddValuation v hH K q₁ = x at h2 ⊢
    induction x using WithTop.recTopCoe with
    | top => exact le_top
    | coe r =>
      rw [← WithTop.coe_add] at h2
      have h3 : (0 : ℝ) ≤ r + r := by exact_mod_cast h2
      exact_mod_cast (by linarith : (0 : ℝ) ≤ r)
  -- the value of the merged-root coordinate of the base element
  have hy₀val : (henselianSplitChevalleyOrigin hv hH P).val (P.transportedRootDatum.root c₀.1) y₀ =
      0 := by
    have hjcp : IsClosedSubgroup P.pinning.inclusion := P.pinning.isMaximalTorus.2.1
    have hip : IsMaximalSplitTorus P.pinning.inclusion :=
      P.pinning.isMaximalTorus.isMaximalSplitTorus P.pinning.isSplitTorus
    rw [P.transportedRootDatum_root]
    unfold henselianSplitChevalleyOrigin
    rw [GaloisCompatiblePinningData.chevalleyOrigin_value, hy₀,
      piece_val_commutator P.pinning.inclusion P.pinning.isSplitTorus hjcp P.pinning.isRootDatum
        hEp hline hresB hresA hneBA' (P.root_pair hm₀ c₀) _ P.pinning.isConnectedReductive hip _
        ((P.rootMaps rB).toRootParametrization.rationalPoint_mem 1)
        (SplitPinning.RootParametrization.rationalPoint_ne_one _ one_ne_zero)
        ((P.rootMaps rA).toRootParametrization.rationalPoint_mem t₀),
      SplitPinning.chevalleyApartmentOrigin_normalizedRootValue,
      SplitPinning.chevalleyApartmentOrigin_normalizedRootValue, AddValuation.map_one, add_zero]
    have ht : t₀ = σ₀ q₂ := by
      rw [ht₀]
      linear_combination -(hHq σ₀ hσ₀)
    rw [ht, hωinv, hω0]
  -- the values of the induced piece triples
  have hxc : ∀ c : P.PairOrbit m₀, (0 : WithTop ℝ) ≤ (henselianSplitChevalleyOrigin hv hH P).val
      (P.transportedRootDatum.root (P.pairB pB c : P.pinning.rootIndex))
      (P.simplePoint (P.pairB pB c) (P.transportElement c q₁)) := by
    intro c
    rw [GaloisCompatiblePinningData.simplePoint, hsimpleval, hωinv]
    exact hq₁0
  have hyc : ∀ c : P.PairOrbit m₀, (0 : WithTop ℝ) ≤ (henselianSplitChevalleyOrigin hv hH P).val
      (P.transportedRootDatum.root (P.pairA pA c : P.pinning.rootIndex))
      (P.simplePoint (P.pairA pA c) (P.transportElement c (σ₀ q₁))) := by
    intro c
    rw [GaloisCompatiblePinningData.simplePoint, hsimpleval, hωinv, hωinv]
    exact hq₁0
  have hzc : ∀ c : P.PairOrbit m₀, (henselianSplitChevalleyOrigin hv hH P).val
      (P.transportedRootDatum.root (M c).alpha)
      ((M c).xAlpha.rationalPoint (P.transportElement c w)) = 0 := by
    intro c
    have hτ : P.transportElement c • c₀ = c := P.transportElement_smul c
    have hz := hMx (P.transportElement c) c₀ w
    rw [hτ] at hz
    have hc1 : (c : P.pinning.rootIndex) = P.rootIndexAction (P.transportElement c) c₀.1 :=
      (congrArg Subtype.val hτ).symm
    rw [← hz, hw, P.mergedAlpha_eq hm₀ M hM c, hc1, P.transportedRoot_rootIndexAction, hinvo]
    exact hy₀val
  have : Nonempty (P.PairOrbit m₀) := ⟨c₀⟩
  have hr : 0 < Nat.card (P.PairOrbit m₀) := Nat.card_pos
  exact torusRestricted_tripleProd_eq_zero hv hH P s hEK hSK haK0 haK hline
    (P.a2PieceFamily s hm₀ hS hpA hpB hpq hline M hM hT hmax hjc hcent) hr _ _ _
    (fun l => hmemT _ _ ((P.rootMaps _).toRootParametrization.rationalPoint_mem _))
    (fun l => hmemT _ _ ((M (P.pieceEquiv m₀ l)).xAlpha.rationalPoint_mem _))
    (fun l => hmemT _ _ ((P.rootMaps _).toRootParametrization.rationalPoint_mem _))
    (fun l => hxc (P.pieceEquiv m₀ l)) (fun l => hzc (P.pieceEquiv m₀ l))
    (fun l => hyc (P.pieceEquiv m₀ l))

end IntegerValuationBuildingData

end Langlands.Geometry.Building
