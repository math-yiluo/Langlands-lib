import Langlands.Global.AdelicLeviRelativeTruncationProjection
import Langlands.Global.AdelicTwistedPairingIntegrand
import Langlands.Global.AdelicCuspidalExponentBoundednessProof
import Langlands.Global.AdelicAdjunctionRefold
import Langlands.Global.ArthurSiegelPartitionProof
import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct
import Langlands.Global.AdelicIntertwiningAdjunctionReduction
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.AdelicTwistedPairingConvergence
import Langlands.Global.AdelicLeviPairingKernelOfFunctions

/-! # The cutoffs in the square-integrable Levi pairing

The weight in Lapid's relative partition of the pairing (§5.1, p. 317 and §5.2,
p. 320) is constant on the fibres used in the projection identity. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported NNReal ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

namespace Langlands.Global.ArthurTruncation

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces ParabolicIwasawaMeasure
  InducedInnerProductIntegrable Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Pts" => AdelicGroupPoints F G
local notation "Roots" => characterLattice T
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "J[" S "]" => (Fam).finsetIndex S
local notation "M[" S "]" => (Fam).M J[S]
local notation "P[" S "]" => (Fam).P J[S]
local notation "ι[" S "]" => map F M[S] G ((Fam).l J[S] ≫ (Fam).p J[S])
local notation "Γ[" S "]" => rationalImage F ((Fam).p J[S])
local notation "Γ₀[" S "]" =>
  parabolicQuotientSubgroup F ((Fam).p J[S]) ((Fam).iU J[S]) ((Fam).l J[S])
local notation "Pᵣ[" S "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν (S : Set Roots))
local notation "C[" R "," Q "]" =>
  RelativeCosets (F := F) (i := i) (ν := ν) (R : Set Roots) (Q : Set Roots)
local notation "U[" S "]" =>
  AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range ((Fam).iU J[S] ≫ (Fam).p J[S]))
local notation "μ[" S "]" => LeftCosetSpace.discreteQuotientMeasure Γ[S]
  (IsDiscrete.mono (isDiscrete_rationalSubgroup F G)
    (rationalImage_le_rationalSubgroup ((Fam).p J[S]))) (Measure.haar : Measure Pts)
local notation "Λ[" S "," t "]" => relativeTruncation hG hi D hK hρ S t
local notation "τ[" R "," Q "," t "]" =>
  fun g : Pts => (ArthurRelative.tau hG hi ν D (R : Set Roots) (Q : Set Roots)
    (height hi hK hρ g - t) : ℂ)

/-- The height for `Q` is unchanged by the rational parabolic, adelic radical and
norm-one Levi of `R ⊆ Q`. -/
private theorem familyHeight_invariant_of_le {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hKQ : IsIwasawaCompact ((Fam).p J[SQ]) K) :
    (∀ a ∈ Γ[SR], ∀ x, hKQ.height (a * x) = hKQ.height x) ∧
    (∀ (u : U[SR]) (x : Pts), hKQ.height (u.val * x) = hKQ.height x) ∧
    (∀ (m : normOneSubgroup F M[SR]) (x : Pts),
      hKQ.height (ι[SR] m.val * x) = hKQ.height x) := by
  have hle : J[SR] ≤ J[SQ] := by
    change (SR : Set Roots) ∩ simpleRelativeRoots i ν ⊆ (SQ : Set Roots) ∩ simpleRelativeRoots i ν
    exact inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
  have hrange := ((Fam).le_iff_range_le J[SR] J[SQ]).mp hle
  let : IsClosedImmersion ((Fam).p J[SQ]).hom.hom.left := (Fam).isClosedImmersion_p J[SQ]
  refine ⟨?_, fun u x => (Fam).height_radical_mul hle hKQ u.2 x, ?_⟩
  · intro a ha x
    obtain ⟨d, rfl⟩ := rationalImage_le_of_range_le _ _ hrange ha
    exact hKQ.height_rational_mul d x
  · intro m x
    let : Mono ((Fam).p J[SQ]).hom.hom.left :=
      ((Fam).isCompatible J[SQ]).parabolic.isClosedSubgroup.mono
    let j : M[SR] ⟶ P[SQ] := SubgroupFunctor.rangeFactor
      ((Fam).l J[SR] ≫ (Fam).p J[SR]) ((Fam).p J[SQ])
      ((SubgroupFunctor.range_comp_le _ _).trans hrange)
    have hj : j ≫ (Fam).p J[SQ] = (Fam).l J[SR] ≫ (Fam).p J[SR] :=
      SubgroupFunctor.rangeFactor_comp _ _ _
    rw [← hj, map_comp_apply_of_hom, hKQ.height_map_mul,
      characterLog_map_of_mem_normOne j m.2, zero_add]

/-- The relative cutoff depends on `H₀` through its class modulo the `R`-coroot span. -/
private theorem tau_height_eq_of_familyHeight_eq {SR SQ : Finset Roots}
    (hSR : SR ⊆ simpleFinset ν hG hi) (Tp : V T) (x y : Pts)
    (h : (Idempotence.isIwasawaCompact_standard hG hi hν hK J[SR].2).height x =
      (Idempotence.isIwasawaCompact_standard hG hi hν hK J[SR].2).height y) :
    τ[SR,SQ,Tp] x = τ[SR,SQ,Tp] y := by
  classical
  have hker := (parabolicSpacesComparison F G hG T i hi ν hν D J[SR].val J[SR].2).2.2.2.1
  have hspan : height hi hK hρ x - height hi hK hρ y ∈
      Submodule.span ℝ (D.realCorootsOf J[SR].val) := by
    rw [← hker, LinearMap.mem_ker, map_sub, Idempotence.toCharacterDual_height hG hi hν hK hρ J[SR].2,
      Idempotence.toCharacterDual_height hG hi hν hK hρ J[SR].2, sub_eq_zero]
    exact h
  have hSRΔ : (SR : Set Roots) ⊆ simpleRelativeRoots i ν :=
    fun _ ha => (mem_simpleFinset hG hi).mp (hSR ha)
  have hval : J[SR].val = (SR : Set Roots) := Set.inter_eq_left.mpr hSRΔ
  rw [hval] at hspan
  have heq : height hi hK hρ x - Tp = height hi hK hρ y - Tp +
      (height hi hK hρ x - height hi hK hρ y) := by abel
  have := ArthurRelative.finite_indivisibleRoots hG hi
  apply congrArg (fun z : ℤ => (z : ℂ))
  change ArthurCombinatorics.tau (ArthurRelative.rootPairing hG hi D)
      (ArthurRelative.standardIndex hG hi ν (SR : Set Roots))
      (ArthurRelative.standardIndex hG hi ν (SQ : Set Roots))
      (ArthurRelative.toCorootSpan hG hi D (height hi hK hρ x - Tp)) =
    ArthurCombinatorics.tau (ArthurRelative.rootPairing hG hi D)
      (ArthurRelative.standardIndex hG hi ν (SR : Set Roots))
      (ArthurRelative.standardIndex hG hi ν (SQ : Set Roots))
      (ArthurRelative.toCorootSpan hG hi D (height hi hK hρ y - Tp))
  rw [heq, map_add, ArthurCombinatorics.tau_add_of_mem_corootSpan
    (ArthurRelative.base hG hi hν D)
    (ArthurRelative.standardIndex_subset_support hG hi D hν _) _ _
    (toCorootSpan_mem_corootSpan hG hi D hSRΔ hspan)]

/-- The weight `β(H_Q) τ_R^Q(H₀ − T)` is measurable and descends across the
rational parabolic, adelic radical and norm-one Levi of `R`. -/
theorem measurable_invariant_leviPairing_weight {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    (hKQ : IsIwasawaCompact ((Fam).p J[SQ]) K) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[SQ]) (β : C_c(Fin n → ℝ, ℝ)) :
    let W := fun x => (β (parameterCoordinates F P[SQ] e (hKQ.height x)) : ℂ) * τ[SR,SQ,Tp] x
    Measurable W ∧ (∀ a ∈ Γ[SR], ∀ x, W (a * x) = W x) ∧
      (∀ (u : U[SR]) (x : Pts), W (u.val * x) = W x) ∧
      (∀ (m : normOneSubgroup F M[SR]) (x : Pts), W (ι[SR] m.val * x) = W x) := by
  have hSR := hRQ.trans hSQ
  have hSQΔ : (SQ : Set Roots) ⊆ simpleRelativeRoots i ν :=
    fun _ ha => (mem_simpleFinset hG hi).mp (hSQ ha)
  let : IsClosedImmersion ((Fam).p J[SQ]).hom.hom.left := (Fam).isClosedImmersion_p J[SQ]
  let WQ := fun x => (β (parameterCoordinates F P[SQ] e (hKQ.height x)) : ℂ)
  have hWm : Measurable WQ :=
    (Complex.continuous_ofReal.comp (β.continuous.comp (hKQ.continuous_heightCoordinates e))).measurable
  have hτm := measurable_tau_relative hG hi D hK hρ (SR : Set Roots) hSQΔ Tp
  have hKR := Idempotence.isIwasawaCompact_standard hG hi hν hK J[SR].2
  obtain ⟨hQΓ, hQU, hQ₁⟩ := familyHeight_invariant_of_le hG hi hν hRQ hKQ
  obtain ⟨hRΓ, hRU, hR₁⟩ := familyHeight_invariant_of_le hG hi hν (SR := SR) Subset.rfl hKR
  have heq {x y : Pts} (h₁ : hKQ.height x = hKQ.height y) (h₂ : hKR.height x = hKR.height y) :
      WQ x * τ[SR,SQ,Tp] x = WQ y * τ[SR,SQ,Tp] y :=
    congrArg₂ (· * ·) (congrArg (fun H => (β (parameterCoordinates F P[SQ] e H) : ℂ)) h₁)
      (tau_height_eq_of_familyHeight_eq hG hi hν D hK hρ hSR Tp x y h₂)
  exact ⟨hWm.mul hτm, fun a ha x => heq (hQΓ a ha x) (hRΓ a ha x),
    fun u x => heq (hQU u x) (hRU u x), fun m x => heq (hQ₁ m x) (hR₁ m x)⟩

set_option maxHeartbeats 1800000 in
/-- Integrating the relative partition of `φ` over `Q(F) \ G(𝔸)` gives the sum of
the unfolded mixed pairings over `R(F) \ G(𝔸)`. -/
theorem integral_relative_partition {SQ : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi)
    (Tp : V T) (hKQ : IsIwasawaCompact ((Fam).p J[SQ]) K) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[SQ]) (β : C_c(Fin n → ℝ, ℝ))
    {φ ψ : Pts → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφ : IsLeftInvariantUnder F G Γ₀[SQ] φ) (hψ : IsLeftInvariantUnder F G Γ₀[SQ] ψ) :
    let W := fun x => (β (parameterCoordinates F P[SQ] e (hKQ.height x)) : ℂ)
    let f := fun (SR : Finset Roots) x => (W x * τ[SR,SQ,Tp] x) * Λ[SR,Tp] φ x * starRingEnd ℂ (ψ x)
    (∀ SR ∈ SQ.powerset, Integrable (fun q : LeftCosetSpace Γ[SR] => f SR q.out) μ[SR]) →
    ∫ q : LeftCosetSpace Γ[SQ], W q.out * φ q.out * starRingEnd ℂ (ψ q.out) ∂μ[SQ] =
      ∑ SR ∈ SQ.powerset, ∫ q : LeftCosetSpace Γ[SR], f SR q.out ∂μ[SR] := by
  classical
  dsimp only
  intro hint
  let W := fun x => (β (parameterCoordinates F P[SQ] e (hKQ.height x)) : ℂ)
  let f := fun (SR : Finset Roots) x => (W x * τ[SR,SQ,Tp] x) * Λ[SR,Tp] φ x * starRingEnd ℂ (ψ x)
  let rep (SR : Finset Roots) (c : C[SR,SQ]) : Pts := ((c.out : Pᵣ[SQ]) : rationalSubgroup F G).val
  let g (SR : Finset Roots) (x : Pts) : ℂ := ∑' c : C[SR,SQ], f SR (rep SR c * x)
  change ∫ q : LeftCosetSpace Γ[SQ], W q.out * φ q.out * starRingEnd ℂ (ψ q.out) ∂μ[SQ] =
    ∑ SR ∈ SQ.powerset, ∫ q : LeftCosetSpace Γ[SR], f SR q.out ∂μ[SR]
  have hmem {S : Finset Roots} (hS : S ⊆ simpleFinset ν hG hi)
      (a : rationalSubgroup F G) : a ∈ Pᵣ[S] ↔ a.val ∈ Γ[S] := by
    rw [rationalImage_familyParabolic hG hi hν hS]
    exact mem_parabolicRationalSubgroup_iff a
  have hr {SR : Finset Roots} (c : C[SR,SQ]) : rep SR c ∈ Γ[SQ] :=
    (hmem hSQ _).mp c.out.2
  have hφΓ : ∀ a ∈ Γ[SQ], ∀ x, φ (a * x) = φ x :=
    fun a ha x => hφ a ((Fam).rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl ha) x
  have hψΓ : ∀ a ∈ Γ[SQ], ∀ x, ψ (a * x) = ψ x :=
    fun a ha x => hψ a ((Fam).rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl ha) x
  have hpar : IsLocallyBoundedInvariant
      (parabolicRationalImage (Standard.parabolicHom i ν (SQ : Set Roots))) φ := by
    refine ⟨hφc.measurable, ?_, ?_⟩
    · intro A hA
      obtain ⟨b, hb⟩ := (hA.image hφc.norm).bddAbove
      exact ⟨b, fun a ha => hb (mem_image_of_mem _ ha)⟩
    · intro a ha x
      apply hφΓ a _ x
      rw [rationalImage_familyParabolic hG hi hν hSQ]
      exact (Idempotence.mem_parabolicRationalImage_iff (SQ : Set Roots) a).mp ha
  have hφQ : constantTerm F i ν (SQ : Set Roots) φ = φ := by
    rw [constantTerm_eq_familyConstantTerm hG hi hν hSQ]
    exact (Fam).constantTerm_eq_self_of_unipotent_invariant J[SQ]
      (fun a ha => hφ a ((le_sup_left : U[SQ] ≤ Γ₀[SQ]) ha))
  have hWΓ : ∀ a ∈ Γ[SQ], ∀ x, W (a * x) = W x := by
    intro a ha x
    have he := (familyHeight_invariant_of_le hG hi hν (SR := SQ) Subset.rfl hKQ).1 a ha x
    simp only [W, he]
  have heq (x : Pts) : W x * φ x * starRingEnd ℂ (ψ x) = ∑ SR ∈ SQ.powerset, g SR x := by
    have hpart := ((truncationCancellation F G T i ν hG hi hν D K hK hρ Tp).2 SQ
      (Finset.mem_powerset.mpr hSQ) φ hpar x).2.2
    have hpart' : (∑ SR ∈ SQ.powerset, ∑' c : C[SR,SQ],
        Λ[SR,Tp] φ (rep SR c * x) * τ[SR,SQ,Tp] (rep SR c * x)) = φ x := by
      exact hpart.trans (congrFun hφQ x)
    rw [← hpart', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun SR _ => ?_
    simp only [g, f, hWΓ _ (hr _), hψΓ _ (hr _)]
    rw [← tsum_mul_left, ← tsum_mul_right]
    exact tsum_congr fun _ => by ring
  have hunfold (SR : Finset Roots) (hSR : SR ∈ SQ.powerset) :
      Integrable (fun q : LeftCosetSpace Γ[SQ] => g SR q.out) μ[SQ] ∧
      ∫ q : LeftCosetSpace Γ[SQ], g SR q.out ∂μ[SQ] =
        ∫ q : LeftCosetSpace Γ[SR], f SR q.out ∂μ[SR] := by
    have hRQ := Finset.mem_powerset.mp hSR
    have hSR' := hRQ.trans hSQ
    have hle : J[SR] ≤ J[SQ] := by
      change (SR : Set Roots) ∩ simpleRelativeRoots i ν ⊆ (SQ : Set Roots) ∩ simpleRelativeRoots i ν
      exact inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
    have hΓ := rationalImage_le_of_range_le _ _ (((Fam).le_iff_range_le J[SR] J[SQ]).mp hle)
    obtain ⟨hWm, hWg, -, -⟩ := measurable_invariant_leviPairing_weight hG hi hν D hK hρ
      hRQ hSQ Tp hKQ e β
    obtain ⟨hΛm, hΛg, -⟩ := measurable_invariant_relativeTruncation hG hi hν D hK hρ hRQ hSQ Tp hφc hφ
    have hfm : Measurable (f SR) := (hWm.mul hΛm).mul (Complex.continuous_conj.measurable.comp hψc.measurable)
    have hfg : ∀ a ∈ Γ[SR], ∀ x, f SR (a * x) = f SR x := by
      intro a ha x
      have hw : W (a * x) * τ[SR,SQ,Tp] (a * x) = W x * τ[SR,SQ,Tp] x := hWg a ha x
      simp only [f, hw, hΛg a ha, hψΓ a (hΓ ha)]
    have hrep_unique (a : Pᵣ[SQ]) (c : C[SR,SQ]) :
        a.val.val * (rep SR c)⁻¹ ∈ Γ[SR] ↔ c = Quotient.mk'' a := by
      change (a.val * (c.out : Pᵣ[SQ]).val⁻¹ : rationalSubgroup F G).val ∈ Γ[SR] ↔ _
      refine (hmem hSR' _).symm.trans ?_
      have hrel : QuotientGroup.rightRel (Pᵣ[SR].subgroupOf Pᵣ[SQ]) c.out a ↔
          a.val * (c.out : Pᵣ[SQ]).val⁻¹ ∈ Pᵣ[SR] := by
        rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      rw [← hrel]
      exact ⟨fun h => (Quotient.out_eq c).symm.trans (Quotient.sound' h),
        fun h => Quotient.exact' ((Quotient.out_eq c).trans h)⟩
    have huniq : ∀ a ∈ Γ[SQ], ∃! c : C[SR,SQ], a * (rep SR c)⁻¹ ∈ Γ[SR] := by
      intro a ha
      let a' : rationalSubgroup F G := ⟨a, rationalImage_le_rationalSubgroup _ ha⟩
      let b : Pᵣ[SQ] := ⟨a', (hmem hSQ a').mpr ha⟩
      refine ⟨Quotient.mk'' b, (hrep_unique b _).mpr rfl, fun c hc => (hrep_unique b c).mp hc⟩
    have hg : ∀ (a : Γ[SQ]) (x : Pts), g SR (a.val * x) = g SR x := by
      intro a x
      let a' : rationalSubgroup F G := ⟨a.val, rationalImage_le_rationalSubgroup _ a.2⟩
      let b : Pᵣ[SQ] := ⟨a', (hmem hSQ a').mpr a.2⟩
      have hfR (d : rationalSubgroup F G) (hd : d ∈ Pᵣ[SR]) (z : rationalSubgroup F G) :
          f SR ((d * z).val * x) = f SR (z.val * x) := by
        simpa only [Subgroup.coe_mul, mul_assoc] using
          (hfg d.val ((hmem hSR' _).mp hd) (z.val * x))
      simpa only [g, rep, Subgroup.coe_mul, mul_assoc] using
        tsum_nestedCosets_mul_right (Pᵣ[SR]) (Pᵣ[SQ]) b
          (fun z : rationalSubgroup F G => f SR (z.val * x)) hfR
    exact EisensteinConstantTerm.unfold_discreteQuotientMeasure (Measure.haar : Measure Pts)
      hΓ (IsDiscrete.mono (isDiscrete_rationalSubgroup F G) (rationalImage_le_rationalSubgroup _))
      (IsDiscrete.mono (isDiscrete_rationalSubgroup F G) (rationalImage_le_rationalSubgroup _))
      (rep SR) hr huniq hfm (fun a x => hfg a.val a.2 x) hg (fun _ => rfl) (hint SR hSR)
  simp_rw [heq]
  rw [integral_finsetSum _ (fun SR hSR => (hunfold SR hSR).1)]
  exact Finset.sum_congr rfl fun SR hSR => (hunfold SR hSR).2

/-- In the pairing at zero for untwisted square-integrable forms, the character
factor is the inverse parabolic modulus. -/
theorem neg_halfModulusParameter_add_conj
    (P : GroupScheme (Spec (CommRingCat.of F))) [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] :
    -(halfModulusParameter F P + parameterConj F P (halfModulusParameter F P)) =
      -modulusParameter F P := by
  have hconj : parameterConj F P (halfModulusParameter F P) = halfModulusParameter F P := by
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_natCast (starRingEnd ℂ) 2
    simp [halfModulusParameter, parameterConj_tmul, htwo]
  rw [hconj, neg_inj, ← sub_eq_zero, sub_eq_neg_add, ← add_assoc]
  exact neg_modulus_add_half_add_half

/-- The \(R\)-term at zero, with the two functions in the kernel supplied separately. -/
def leviPairingIntegrandAtZero (SR SQ : Finset Roots) (JQ : Set Roots) (Tp : V T) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν JQ))
    (β : (Fin n → ℝ) → ℝ) (f₁ f₂ : Pts → ℂ) (k : K)
    (m : AdelicGroupPoints F (Standard.leviScheme i ν JQ)) : ℂ :=
  let mP := map F _ _ (Standard.leviToParabolic i ν JQ) m
  let g := map F _ G (Standard.parabolicHom i ν JQ) mP
  (β (parameterCoordinates F _ e (characterLog F _ mP)) : ℂ) *
    parameterPower F _ (-(halfModulusParameter F _ + parameterConj F _ (halfModulusParameter F _))) mP *
      leviPairingKernelOf hG hi D hK hρ SR SQ Tp 0 f₁ f₂ g k.val

set_option maxHeartbeats 2000000 in
/-- Iwasawa coordinates at `Q` identify the mixed relative term on `R(F) \ G(𝔸)`
with the integral over `K × (R ∩ M_Q)(F) \ M_Q(𝔸)`. The second function can itself
be a relative truncation. -/
theorem integrable_integral_relative_pairing_iff_levi
    {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    (hKQ : IsIwasawaCompact ((Fam).p J[SQ]) K)
    (μM : Measure (AdelicGroupPoints F M[SQ])) [μM.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact ((Fam).p J[SQ])
      ((Fam).iU J[SQ]) ((Fam).l J[SQ]) μM)
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[SQ])
    (β : C_c(Fin n → ℝ, ℝ)) {φ f : Pts → ℂ}
    (hφc : Continuous φ) (hφ : IsLeftInvariantUnder F G Γ₀[SQ] φ)
    (hfm : Measurable f) (hfΓ : ∀ a ∈ Γ[SR], ∀ x, f (a * x) = f x)
    (hfU : ∀ (u : U[SQ]) (x : Pts), f (u.val * x) = f x) :
    let W := fun x => (β (parameterCoordinates F _ e (hKQ.height x)) : ℂ)
    let A := fun x => (W x * τ[SR,SQ,Tp] x) * Λ[SR,Tp] φ x * starRingEnd ℂ (f x)
    let ΓM := leviParabolicRationalSubgroup i ν (SR : Set Roots) J[SQ].val
    let μK := compactHaarProbability F G K hK.isCompact
    let μM' := leviParabolicQuotientMeasure i ν (SR : Set Roots) J[SQ].val μM
    let B := fun z : K × LeftCosetSpace ΓM =>
      leviPairingIntegrandAtZero hG hi D hK hρ SR SQ J[SQ].val Tp e β (Λ[SR,Tp] φ) f z.1 z.2.out
    (Integrable (fun q : LeftCosetSpace Γ[SR] => A q.out) μ[SR] ↔ Integrable B (μK.prod μM')) ∧
      ∫ q : LeftCosetSpace Γ[SR], A q.out ∂μ[SR] = ∫ z, B z ∂(μK.prod μM') := by
  let W := fun x => (β (parameterCoordinates F P[SQ] e (hKQ.height x)) : ℂ)
  let A := fun x => (W x * τ[SR,SQ,Tp] x) * Λ[SR,Tp] φ x * starRingEnd ℂ (f x)
  have hle : J[SR] ≤ J[SQ] := by
    change (SR : Set Roots) ∩ simpleRelativeRoots i ν ⊆ (SQ : Set Roots) ∩ simpleRelativeRoots i ν
    exact inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
  have hUle : U[SQ] ≤ U[SR] := (Fam).radical_le_of_le hle _
  obtain ⟨hWm, hWΓ, hWU, -⟩ :=
    measurable_invariant_leviPairing_weight hG hi hν D hK hρ hRQ hSQ Tp hKQ e β
  obtain ⟨hΛm, hΛΓ, hΛU⟩ := measurable_invariant_relativeTruncation
    hG hi hν D hK hρ hRQ hSQ Tp hφc hφ
  have hAm : Measurable A := (hWm.mul hΛm).mul (Complex.continuous_conj.measurable.comp hfm)
  have hAΓ : ∀ a ∈ Γ[SR], ∀ x, A (a * x) = A x := by
    intro a ha x
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hWΓ a ha x) (hΛΓ a ha x))
      (congrArg (starRingEnd ℂ) (hfΓ a ha x))
  have hAU : ∀ (u : U[SQ]) (x : Pts), A (u.val * x) = A x := by
    intro u x
    let uR : U[SR] := ⟨u.val, hUle u.2⟩
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hWU uR x) (hΛU uR x))
      (congrArg (starRingEnd ℂ) (hfU u x))
  let ΓM : Subgroup (AdelicGroupPoints F M[SQ]) :=
    leviParabolicRationalSubgroup i ν (SR : Set Roots) J[SQ].val
  have hΓM : ∀ m ∈ rationalSubgroup F M[SQ], m ∈ ΓM ↔ ι[SQ] m ∈ Γ[SR] := by
    intro m hm
    rw [rationalImage_familyParabolic hG hi hν (hRQ.trans hSQ)]
    exact (and_iff_right hm).trans (Idempotence.mem_parabolicRationalImage_iff (SR : Set Roots) _)
  obtain ⟨hint, heq⟩ := (Fam).integrable_integral_rationalImage_iff_levi_of_le
    (R := J[SR]) (Q := J[SQ]) hle hK.isCompact μM hμM ΓM inf_le_left hΓM hAm hAΓ hAU
  let : IsClosedImmersion ((Fam).p J[SQ]).hom.hom.left := (Fam).isClosedImmersion_p J[SQ]
  let : IsAffine (P[SQ]).X.left := (Fam).affineP J[SQ]
  have hcoord (k : K) (m : AdelicGroupPoints F M[SQ]) :
      hKQ.height (ι[SQ] m * k.val) = characterLog F P[SQ] (map F _ _ ((Fam).l J[SQ]) m) := by
    exact hKQ.height_eq k.2 (by rw [map_comp_apply])
  have hτ (k : K) (m : AdelicGroupPoints F M[SQ]) :
      τ[SR,SQ,Tp] (ι[SQ] m * k.val) = τ[SR,SQ,Tp] (ι[SQ] m) := by
    simp only [height, hK.height_mul_right (ι[SQ] m) k.2]
  have hι (m : AdelicGroupPoints F M[SQ]) :
      map F (Standard.parabolicScheme i ν J[SQ].val) G (Standard.parabolicHom i ν J[SQ].val)
        (map F (Standard.leviScheme i ν J[SQ].val) (Standard.parabolicScheme i ν J[SQ].val)
          (Standard.leviToParabolic i ν J[SQ].val) m) = ι[SQ] m :=
    (map_comp_apply ((Fam).l J[SQ]) ((Fam).p J[SQ]) m).symm
  have hchange (k : K) (m : AdelicGroupPoints F M[SQ]) :
      (inverseModulus ((Fam).l J[SQ]) m : ℂ) * A (ι[SQ] m * k.val) =
        leviPairingIntegrandAtZero hG hi D hK hρ SR SQ J[SQ].val Tp e β (Λ[SR,Tp] φ) f k m := by
    dsimp only [leviPairingIntegrandAtZero, leviPairingKernelOf]
    rw [hι m]
    simp only [A, W, hcoord, hτ, ofReal_inverseModulus, neg_halfModulusParameter_add_conj,
      LinearMap.zero_apply, Complex.exp_zero, mul_one]
    let mP := map F M[SQ] P[SQ] ((Fam).l J[SQ]) m
    let b : ℂ := β (parameterCoordinates F P[SQ] e (characterLog F P[SQ] mP))
    let c := parameterPower F P[SQ] (-modulusParameter F P[SQ]) mP
    let t := τ[SR,SQ,Tp] (ι[SQ] m)
    let u := Λ[SR,Tp] φ (ι[SQ] m * k.val)
    let v := starRingEnd ℂ (f (ι[SQ] m * k.val))
    change c * (b * t * u * v) = b * c * (u * v * t)
    ac_rfl
  have hμ : LeftCosetSpace.discreteQuotientMeasure ΓM
      ((isDiscrete_rationalSubgroup F M[SQ]).mono
        (show ΓM ≤ rationalSubgroup F M[SQ] from inf_le_left)) μM =
      leviParabolicQuotientMeasure i ν (SR : Set Roots) J[SQ].val μM := rfl
  rw [hμ] at hint heq
  constructor
  · constructor
    · intro h
      exact (hint.mp h).congr (Filter.Eventually.of_forall fun z => hchange z.1 z.2.out)
    · intro h
      exact hint.mpr (h.congr (Filter.Eventually.of_forall fun z => (hchange z.1 z.2.out).symm))
  · calc
      _ = ∫ z : K × LeftCosetSpace ΓM,
          (inverseModulus ((Fam).l J[SQ]) z.2.out : ℂ) * A (ι[SQ] z.2.out * z.1.val)
          ∂((compactHaarProbability F G K hK.isCompact).prod
            (leviParabolicQuotientMeasure i ν (SR : Set Roots) J[SQ].val μM)) := heq
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun z => hchange z.1 z.2.out)

set_option maxHeartbeats 1600000 in
/-- The induced inner product is the integral of `β(H_Q) φ · conj ψ` over the full rational
quotient at `Q`. The inverse modulus in its definition comes from Iwasawa integration. -/
theorem integrable_and_inducedInnerProduct_eq_quotient
    (SQ : Finset Roots) (hKQ : IsIwasawaCompact ((Fam).p J[SQ]) K)
    (μM : Measure (AdelicGroupPoints F M[SQ])) [μM.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact ((Fam).p J[SQ])
      ((Fam).iU J[SQ]) ((Fam).l J[SQ]) μM)
    {n N d : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[SQ])
    (β : C_c(Fin n → ℝ, ℝ)) (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hs)
    {φ ψ : Pts → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hs hcalc
      ((Fam).p J[SQ]) ((Fam).iU J[SQ]) ((Fam).l J[SQ]) φ)
    (hψ : IsSquareIntegrableInducedForm K hK.isCompact rho hs hcalc
      ((Fam).p J[SQ]) ((Fam).iU J[SQ]) ((Fam).l J[SQ]) ψ) :
    let A := fun x => (β (parameterCoordinates F P[SQ] e (hKQ.height x)) : ℂ) *
      φ x * starRingEnd ℂ (ψ x)
    Integrable (fun q : LeftCosetSpace Γ[SQ] => A q.out) μ[SQ] ∧
      inducedInnerProduct K hK.isCompact ((Fam).p J[SQ]) ((Fam).l J[SQ]) μM e β φ ψ =
        ∫ q : LeftCosetSpace Γ[SQ], A q.out ∂μ[SQ] := by
  let Q := J[SQ]
  let P := P[SQ]
  let M := M[SQ]
  let A := fun x => (β (parameterCoordinates F P e (hKQ.height x)) : ℂ) *
    φ x * starRingEnd ℂ (ψ x)
  let : IsClosedImmersion ((Fam).p Q).hom.hom.left := (Fam).isClosedImmersion_p Q
  let hcompat := (Fam).isCompatible Q
  have hAm : Measurable A :=
    ((Complex.continuous_ofReal.comp (β.continuous.comp (hKQ.continuous_heightCoordinates e))).mul
      hφ.1.2.1.1 |>.mul (Complex.continuous_conj.comp hψ.1.2.1.1)).measurable
  obtain ⟨hΓ, hU, -⟩ :=
    familyHeight_invariant_of_le hG hi hν (SR := SQ) Subset.rfl hKQ
  have hAΓ (a : Pts) (ha : a ∈ Γ[SQ]) (x : Pts) : A (a * x) = A x := by
    have ha' : a ∈ Γ₀[SQ] := (Fam).rationalImage_le_parabolicQuotientSubgroup_of_le le_rfl ha
    simp only [A, hΓ a ha x, hφ.1.1 a ha' x, hψ.1.1 a ha' x]
  have hAU (u : U[SQ]) (x : Pts) : A (u.val * x) = A x := by
    have hu : u.val ∈ Γ₀[SQ] := (le_sup_left : U[SQ] ≤ Γ₀[SQ]) u.2
    simp only [A, hU u x, hφ.1.1 u.val hu x, hψ.1.1 u.val hu x]
  obtain ⟨hI, heq⟩ :=
    (Fam).integrable_integral_rationalImage_iff_levi (R := Q) hK.isCompact μM hμM hAm hAΓ hAU
  obtain ⟨_, _, π, _, _, hπ, _⟩ := hcompat.levi.exists_unipotentRadical_retraction
  have hprod : Integrable (inducedInnerProductIntegrand K ((Fam).p Q) ((Fam).l Q) e β φ ψ)
      ((compactHaarProbability F G K hK.isCompact).prod
        (LeftCosetSpace.discreteQuotientMeasure (rationalSubgroup F M)
          (isDiscrete_rationalSubgroup F M) μM)) :=
    integrable_inducedInnerProduct_integrand e hcompat.levi.isConnectedReductive hcompat.splitComponent
      hcompat.splitComponent.isCentralSplitTorus.1.1 hπ μM β.continuous β.hasCompactSupport hφ hψ
  have hpoint (z : K × RationalQuotient F M) :
      (inverseModulus ((Fam).l Q) z.2.out : ℂ) * A (ι[SQ] z.2.out * z.1.val) =
        inducedInnerProductIntegrand K ((Fam).p Q) ((Fam).l Q) e β φ ψ z := by
    have hm : hKQ.height (ι[SQ] z.2.out * z.1.val) =
        characterLog F P (map F M P ((Fam).l Q) z.2.out) :=
      hKQ.height_eq z.1.2 (by rw [map_comp_apply])
    unfold A
    rw [hm]
    simp only [inducedInnerProductIntegrand, ofReal_inverseModulus, map_comp_apply]
    ring
  refine ⟨hI.mpr (hprod.congr (Filter.Eventually.of_forall fun z => (hpoint z).symm)), ?_⟩
  exact (inducedInnerProduct_eq_integral_prod K hK.isCompact ((Fam).p Q) ((Fam).l Q) μM e β hprod).trans
    ((integral_congr_ae (Filter.Eventually.of_forall fun z => (hpoint z).symm)).trans heq.symm)

theorem leviPairingIntegrandAtZero_relativeTruncation (SR SQ : Finset Roots) (Tp : V T) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F
      (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (β : (Fin n → ℝ) → ℝ) (φ ψ : Pts → ℂ) (k : K)
    (m : AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots))) :
    leviPairingIntegrandAtZero hG hi D hK hρ SR SQ (SQ : Set Roots) Tp e β
        (Λ[SR,Tp] φ) (Λ[SR,Tp] ψ) k m =
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β
        (halfModulusParameter F _) (halfModulusParameter F _) 0 φ ψ k m := by
  simp only [leviPairingIntegrandAtZero, leviPairingKernelOf, leviTwistedPairingIntegrand]
  ring

set_option maxHeartbeats 1600000 in
/-- Iwasawa at \(Q\), with the Levi written using the simple-root set. -/
theorem integrable_integral_relative_pairing_iff_leviKernel
    {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    (hKQ : IsIwasawaCompact ((Fam).p J[SQ]) K) (JQ : Set Roots) (hJQ : JQ = J[SQ].val)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν JQ))) [hhaar : μM.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact (Standard.parabolicHom i ν JQ)
      (Standard.unipotentToParabolic i ν JQ) (Standard.leviToParabolic i ν JQ) μM)
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν JQ))
    (β : C_c(Fin n → ℝ, ℝ)) {φ f : Pts → ℂ}
    (hφc : Continuous φ) (hφ : IsLeftInvariantUnder F G Γ₀[SQ] φ)
    (hfm : Measurable f) (hfΓ : ∀ a ∈ Γ[SR], ∀ x, f (a * x) = f x)
    (hfU : ∀ (u : U[SQ]) (x : Pts), f (u.val * x) = f x) :
    let eQ : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[SQ] :=
      Eq.rec (motive := fun J _ =>
        (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J)) e hJQ
    let W := fun x => (β (parameterCoordinates F _ eQ (hKQ.height x)) : ℂ)
    let A := fun x => (W x * τ[SR,SQ,Tp] x) * Λ[SR,Tp] φ x * starRingEnd ℂ (f x)
    let ΓM := leviParabolicRationalSubgroup i ν (SR : Set Roots) JQ
    let μK := compactHaarProbability F G K hK.isCompact
    let μM' := leviParabolicQuotientMeasure i ν (SR : Set Roots) JQ μM
    let B := fun z : K × LeftCosetSpace ΓM =>
      leviPairingIntegrandAtZero hG hi D hK hρ SR SQ JQ Tp e β (Λ[SR,Tp] φ) f z.1 z.2.out
    (Integrable (fun q : LeftCosetSpace Γ[SR] => A q.out) μ[SR] ↔ Integrable B (μK.prod μM')) ∧
      ∫ q : LeftCosetSpace Γ[SR], A q.out ∂μ[SR] = ∫ z, B z ∂(μK.prod μM') := by
  subst JQ
  let μQ : Measure (AdelicGroupPoints F M[SQ]) := μM
  let : μQ.IsHaarMeasure := hhaar
  exact integrable_integral_relative_pairing_iff_levi hG hi hν D hK hρ hRQ hSQ Tp hKQ μQ hμM
    e β hφc hφ hfm hfΓ hfU

/-- A standard Levi admits a Haar measure compatible with ambient Iwasawa integration. -/
theorem exists_compatibleLeviPairingMeasure (hKmax : IsMaximalCompactSubgroup F G K)
    (SR : Finset Roots) :
    ∃ μR : Measure (AdelicGroupPoints F M[SR]), μR.IsHaarMeasure ∧
      IsIwasawaCompatibleMeasure K hK.isCompact ((Fam).p J[SR]) ((Fam).iU J[SR])
        ((Fam).l J[SR]) μR := by
  let R := J[SR]
  let : IsClosedImmersion ((Fam).p R).hom.hom.left := (Fam).isClosedImmersion_p R
  let : IsClosedImmersion ((Fam).iU R ≫ (Fam).p R).hom.hom.left := (Fam).closedU R
  let : IsAffine ((Fam).P R).X.left := (Fam).affineP R
  let : IsAffine ((Fam).M R).X.left := (Fam).affineM R
  let : LocallyOfFiniteType ((Fam).M R).X.hom := (Fam).finiteTypeM R
  let : IsAffine ((Fam).U R).X.left := (Fam).affineU R
  exact iwasawaCompatibleMeasureExistence F G ((Fam).P R) ((Fam).M R) ((Fam).U R) ((Fam).A R)
    ((Fam).p R) ((Fam).iU R) ((Fam).l R) ((Fam).a R) ((Fam).rootPresentation R)
    hG ((Fam).isUnipotentRadical R) K (Idempotence.isIwasawaCompact_standard hG hi hν hK R.2) hKmax

set_option maxHeartbeats 1600000 in
/-- The full rational quotient formula for a \(Q\) presented by its simple roots. -/
theorem integrable_and_inducedInnerProduct_eq_quotient_of_index
    (SQ : Finset Roots) (hKQ : IsIwasawaCompact ((Fam).p J[SQ]) K)
    (JQ : Set Roots) (hJQ : JQ = J[SQ].val)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν JQ))) [hhaar : μM.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact (Standard.parabolicHom i ν JQ)
      (Standard.unipotentToParabolic i ν JQ) (Standard.leviToParabolic i ν JQ) μM)
    {n N d : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν JQ))
    (β : C_c(Fin n → ℝ, ℝ)) (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hs)
    {φ ψ : Pts → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hs hcalc (Standard.parabolicHom i ν JQ)
      (Standard.unipotentToParabolic i ν JQ) (Standard.leviToParabolic i ν JQ) φ)
    (hψ : IsSquareIntegrableInducedForm K hK.isCompact rho hs hcalc (Standard.parabolicHom i ν JQ)
      (Standard.unipotentToParabolic i ν JQ) (Standard.leviToParabolic i ν JQ) ψ) :
    let eQ : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[SQ] :=
      Eq.rec (motive := fun J _ =>
        (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J)) e hJQ
    let A := fun x => (β (parameterCoordinates F P[SQ] eQ (hKQ.height x)) : ℂ) *
      φ x * starRingEnd ℂ (ψ x)
    Integrable (fun q : LeftCosetSpace Γ[SQ] => A q.out) μ[SQ] ∧
      inducedInnerProduct K hK.isCompact (Standard.parabolicHom i ν JQ)
        (Standard.leviToParabolic i ν JQ) μM e β φ ψ =
        ∫ q : LeftCosetSpace Γ[SQ], A q.out ∂μ[SQ] := by
  subst JQ
  let μQ : Measure (AdelicGroupPoints F M[SQ]) := μM
  let : μQ.IsHaarMeasure := hhaar
  exact integrable_and_inducedInnerProduct_eq_quotient hG hi hν hK SQ hKQ μQ hμM e β rho hs hcalc hφ hψ

set_option maxHeartbeats 2400000 in
/-- The relative partition and the projection identity identify the convergent
Levi integral at zero with the induced inner product. The mixed integrability
premise justifies unfolding the partition. -/
theorem leviTwistedTruncatedInnerProduct_eq_inducedInnerProduct
    (hKmax : IsMaximalCompactSubgroup F G K)
    {SQ : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν (SQ : Set Roots))))
    [μM.IsHaarMeasure]
    (hμM : IsIwasawaCompatibleMeasure K hK.isCompact (Standard.parabolicHom i ν (SQ : Set Roots))
      (Standard.unipotentToParabolic i ν (SQ : Set Roots))
      (Standard.leviToParabolic i ν (SQ : Set Roots)) μM)
    {n N d : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν (SQ : Set Roots)))
    (β : C_c(Fin n → ℝ, ℝ)) (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hs)
    {φ ψ : Pts → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hK.isCompact rho hs hcalc
      (Standard.parabolicHom i ν (SQ : Set Roots)) (Standard.unipotentToParabolic i ν (SQ : Set Roots))
      (Standard.leviToParabolic i ν (SQ : Set Roots)) φ)
    (hψ : IsSquareIntegrableInducedForm K hK.isCompact rho hs hcalc
      (Standard.parabolicHom i ν (SQ : Set Roots)) (Standard.unipotentToParabolic i ν (SQ : Set Roots))
      (Standard.leviToParabolic i ν (SQ : Set Roots)) ψ)
    (hconv : IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK hρ SQ μM Tp e β
      (halfModulusParameter F _) (halfModulusParameter F _) φ ψ 0)
    (hmixed : ∀ SR ∈ SQ.powerset,
      Integrable (fun z : K × LeftCosetSpace
          (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)) =>
        leviPairingIntegrandAtZero hG hi D hK hρ SR SQ (SQ : Set Roots) Tp e β (Λ[SR,Tp] φ) ψ z.1 z.2.out)
        ((compactHaarProbability F G K hK.isCompact).prod
          (leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM)))
    (hproj : ∀ SR ∈ SQ.powerset, ∀ x : Pts,
      ∫ q : NormOneRationalQuotient F M[SR],
        Λ[SR,Tp] φ (ι[SR] q.out.val * x) *
          starRingEnd ℂ ((Fam).constantTerm J[SR] ψ (ι[SR] q.out.val * x))
          ∂normOneRationalQuotientHaarMeasure F M[SR] =
        ∫ q : NormOneRationalQuotient F M[SR],
          Λ[SR,Tp] φ (ι[SR] q.out.val * x) *
            starRingEnd ℂ (Λ[SR,Tp] ψ (ι[SR] q.out.val * x))
            ∂normOneRationalQuotientHaarMeasure F M[SR]) :
    leviTwistedTruncatedInnerProduct hG hi D hK hρ SQ μM Tp e β
      (halfModulusParameter F _) (halfModulusParameter F _) φ ψ 0 =
      inducedInnerProduct K hK.isCompact (Standard.parabolicHom i ν (SQ : Set Roots))
        (Standard.leviToParabolic i ν (SQ : Set Roots)) μM e β φ ψ := by
  let Q := J[SQ]
  let hKQ := Idempotence.isIwasawaCompact_standard hG hi hν hK Q.2
  have hJQ := (finsetIndex_val_eq hG hi hν hSQ).symm
  let eQ : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P[SQ] :=
    Eq.rec (motive := fun J _ =>
      (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J)) e hJQ
  let W := fun x => (β (parameterCoordinates F _ eQ (hKQ.height x)) : ℂ)
  let A (SR : Finset Roots) (f : Pts → ℂ) (x : Pts) :=
    (W x * τ[SR,SQ,Tp] x) * Λ[SR,Tp] φ x * starRingEnd ℂ (f x)
  have formInvariant (JQ : Set Roots) (hJ : JQ = Q.val) {f : Pts → ℂ}
      (hf : IsSquareIntegrableInducedForm K hK.isCompact rho hs hcalc
        (Standard.parabolicHom i ν JQ) (Standard.unipotentToParabolic i ν JQ)
        (Standard.leviToParabolic i ν JQ) f) : IsLeftInvariantUnder F G Γ₀[SQ] f := by
    subst JQ
    exact hf.1.1
  have hφinv := formInvariant _ hJQ hφ
  have hψinv := formInvariant _ hJQ hψ
  have hφc := hφ.1.2.1.1
  have hψc := hψ.1.2.1.1
  have hle {SR : Finset Roots} (hRQ : SR ⊆ SQ) : J[SR] ≤ Q := by
    change (SR : Set Roots) ∩ simpleRelativeRoots i ν ⊆ (SQ : Set Roots) ∩ simpleRelativeRoots i ν
    exact inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
  have hMix (SR : Finset Roots) (hSR : SR ∈ SQ.powerset) :
      Integrable (fun q : LeftCosetSpace Γ[SR] => A SR ψ q.out) μ[SR] := by
    have hRQ := Finset.mem_powerset.mp hSR
    exact (integrable_integral_relative_pairing_iff_leviKernel hG hi hν D hK hρ hRQ hSQ Tp hKQ
      (SQ : Set Roots) hJQ μM hμM e β hφc hφinv hψc.measurable
      (fun a ha x => hψinv a ((Fam).rationalImage_le_parabolicQuotientSubgroup_of_le (hle hRQ) ha) x)
      (fun u x => hψinv u.val ((le_sup_left : U[SQ] ≤ Γ₀[SQ]) u.2) x)).1.mpr (hmixed SR hSR)
  have hTerm (SR : Finset Roots) (hSR : SR ∈ SQ.powerset) :
      ∫ q : LeftCosetSpace Γ[SR], A SR ψ q.out ∂μ[SR] =
        ∫ k : K, ∫ q, leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β
          (halfModulusParameter F _) (halfModulusParameter F _) 0 φ ψ k q.out
          ∂leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM
          ∂compactHaarProbability F G K hK.isCompact := by
    have hRQ := Finset.mem_powerset.mp hSR
    obtain ⟨hWm, hWΓ, hWU, hW₁⟩ :=
      measurable_invariant_leviPairing_weight hG hi hν D hK hρ hRQ hSQ Tp hKQ eQ β
    obtain ⟨hΛm, hΛΓ, hΛU⟩ :=
      measurable_invariant_relativeTruncation hG hi hν D hK hρ hRQ hSQ Tp hψc hψinv
    let μL := leviParabolicQuotientMeasure i ν (SR : Set Roots) (SQ : Set Roots) μM
    let μK := compactHaarProbability F G K hK.isCompact
    let B := fun z : K × LeftCosetSpace (leviParabolicRationalSubgroup i ν (SR : Set Roots) (SQ : Set Roots)) =>
      leviTwistedPairingIntegrand hG hi D hK hρ SR SQ Tp e β
        (halfModulusParameter F _) (halfModulusParameter F _) 0 φ ψ z.1 z.2.out
    have hB : Integrable B (μK.prod μL) := hconv SR hSR
    have hBoth := integrable_integral_relative_pairing_iff_leviKernel hG hi hν D hK hρ hRQ hSQ
      Tp hKQ (SQ : Set Roots) hJQ μM hμM e β hφc hφinv hΛm hΛΓ
      (fun u x => hΛU ⟨u.val, (Fam).radical_le_of_le (hle hRQ) _ u.2⟩ x)
    have hB' := hB.congr (Filter.Eventually.of_forall fun z =>
      (leviPairingIntegrandAtZero_relativeTruncation hG hi D hK hρ SR SQ Tp e β φ ψ z.1 z.2.out).symm)
    obtain ⟨μR, hμRh, hμR⟩ := exists_compatibleLeviPairingMeasure hG hi hν hK hKmax SR
    let := hμRh
    have hProjection := integral_weight_mul_relativeTruncation_conj_eq hG hi hν D hK hρ
      hRQ hSQ Tp μR hμR hφc hψc hφinv hψinv hWm hWΓ hWU hW₁
      (hproj SR hSR) (hMix SR hSR) (hBoth.1.mpr hB')
    have : SFinite μL := by
      unfold μL leviParabolicQuotientMeasure LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
      infer_instance
    calc
      _ = ∫ q : LeftCosetSpace Γ[SR], A SR (Λ[SR,Tp] ψ) q.out ∂μ[SR] := hProjection
      _ = ∫ z, B z ∂(μK.prod μL) := hBoth.2.trans
        (integral_congr_ae (Filter.Eventually.of_forall fun z =>
          leviPairingIntegrandAtZero_relativeTruncation hG hi D hK hρ SR SQ Tp e β φ ψ z.1 z.2.out))
      _ = _ := integral_prod B hB
  have hInner := (integrable_and_inducedInnerProduct_eq_quotient_of_index hG hi hν hK SQ hKQ
    (SQ : Set Roots) hJQ μM hμM e β rho hs hcalc hφ hψ).2
  symm
  calc
    _ = ∫ q : LeftCosetSpace Γ[SQ], W q.out * φ q.out * starRingEnd ℂ (ψ q.out) ∂μ[SQ] := hInner
    _ = ∑ SR ∈ SQ.powerset, ∫ q : LeftCosetSpace Γ[SR], A SR ψ q.out ∂μ[SR] :=
      integral_relative_partition hG hi hν D hK hρ hSQ Tp hKQ eQ β hφc hψc hφinv hψinv hMix
    _ = _ := Finset.sum_congr rfl hTerm

end Langlands.Global.ArthurTruncation
