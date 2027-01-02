import Langlands.Stabilization.Spectral.MaximalCutoffIntegrability
import Langlands.Stabilization.Spectral.MixedLeviCutoffProof
import Langlands.Global.AdelicIrreducibleSubrepresentationFormReduction
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.ArthurTruncationChambers

/-! # From the mixed Levi kernel to the one-sided maximal cutoff -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate ENNReal NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.RestrictionSplitCentre Langlands.Archimedean
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

open LeftCosetSpace

/-- A finite norm integral on a source fundamental domain implies integrability
on the target quotient. It suffices that the isomorphism takes the source
subgroup into the target subgroup. -/
theorem integrable_out_of_fundamental_bound
    {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [LocallyCompactSpace A] [LocallyCompactSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (e : A ≃ₜ* B) (Γ : Subgroup A) (Λ : Subgroup B)
    (hΓ : IsDiscrete (Γ : Set A)) (hΛ : IsDiscrete (Λ : Set B))
    (he : ∀ a ∈ Γ, e a ∈ Λ) (f : B → ℂ) (hm : Measurable f)
    (hi : ∀ b ∈ Λ, ∀ y, f (b * y) = f y)
    (hfin : (∫⁻ a in fundamentalDomain Γ hΓ, ‖f (e a)‖ₑ ∂Measure.haar) < ∞) :
    Integrable (fun q : LeftCosetSpace Λ => f q.out) (haarQuotientMeasure Λ hΛ) := by
  refine ⟨(measurable_out_of_invariant Λ hm hi).aestronglyMeasurable, ?_⟩
  change (∫⁻ q : LeftCosetSpace Λ, ‖f q.out‖ₑ ∂discreteQuotientMeasure Λ hΛ Measure.haar) < ∞
  rw [lintegral_discreteQuotientMeasure Λ hΛ Measure.haar hm.enorm
    (fun b hb y => congrArg (‖·‖ₑ) (hi b hb y))]
  let pushed := (Measure.haar : Measure A).map e
  let : pushed.IsHaarMeasure := e.isHaarMeasure_map Measure.haar
  have hs := Measure.isMulLeftInvariant_eq_smul (Measure.haar : Measure B) pushed
  rw [hs, Measure.restrict_smul, lintegral_smul_measure]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  have hme : Measurable e := e.continuous.measurable
  rw [show pushed = (Measure.haar : Measure A).map e from rfl,
    setLIntegral_map (measurableSet_fundamentalDomain Λ hΛ) hm.enorm hme]
  refine lt_of_le_of_lt (setLIntegral_le_setLIntegral_fundamentalDomain Γ hΓ Measure.haar
    ((measurableSet_fundamentalDomain Λ hΛ).preimage hme) ?_ ?_) hfin
  · intro a x hx hax
    change e x ∈ fundamentalDomain Λ hΛ at hx
    let b : Λ := ⟨e a.val, he a.val a.property⟩
    have hb : b = 1 := (fundamentalDomain_unique Λ hΛ (e x)).unique
      (by change e a.val * e x ∈ _; rw [← map_mul]; exact hax)
      (by simpa only [Subgroup.coe_one, one_mul] using hx)
    apply Subtype.ext
    apply e.injective
    rw [Subgroup.coe_one, map_one]
    exact congrArg Subtype.val hb
  · intro a x
    change ‖f (e (a.val * x))‖ₑ = ‖f (e x)‖ₑ
    rw [map_mul, hi _ (he a.val a.property)]

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "A" => AdelicGroupPoints F G

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
include hν in
/-- The alternating chamber sum has just its two endpoint terms. -/
private theorem tau_eq_tauHat_of_codim_one {S P : Finset Roots} (hSP : S ⊆ P)
    (hP : (P : Set Roots) ⊆ Δ) (hcard : P.card - S.card = 1) (H : V T) :
    (ArthurRelative.tau hG hi ν D S P H : ℂ) = (ArthurRelative.tauHat hG hi ν D S P H : ℂ) := by
  have hne : S ≠ P := fun h => by rw [h, Nat.sub_self] at hcard; contradiction
  have hpair : P.powerset.filter (S ⊆ ·) = {S, P} := by
    ext I
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hIP, hSI⟩
      by_cases h : I = S
      · exact Or.inl h
      right
      have hlt := Finset.card_lt_card (show S ⊂ I from ⟨hSI, fun h' => h (Finset.Subset.antisymm h' hSI)⟩)
      exact Finset.eq_of_subset_of_card_le hIP (by omega)
    · rintro (rfl | rfl)
      · exact ⟨hSP, Finset.Subset.refl _⟩
      · exact ⟨Finset.Subset.refl _, hSP⟩
  have h₁ : ArthurRelative.tauHat hG hi ν D S S H = 1 := by
    rw [ArthurRelative.tauHat_eq hG hi D _ ((Finset.coe_subset.mpr hSP).trans hP)]
    simp
  have h₂ : ArthurRelative.tau hG hi ν D P P H = 1 := by
    rw [ArthurRelative.tau_eq hG hi D _ hP]
    simp
  have h := ArthurRelative.sum_tauHat_mul_tau hG hi hν D hSP hP H
  rw [hpair, Finset.sum_pair hne, h₁, h₂, hcard, ite_eq_right hne] at h
  simpa only [Nat.sub_self, pow_zero, pow_one, Int.cast_one, one_mul, mul_one,
    neg_mul, ← sub_eq_add_neg, sub_eq_zero] using h

omit [IsAffine G.X.left] in
include hν in
private theorem relativeTruncation_eq_constantTerm_of_vanishing
    {S : Finset Roots} (hS : (S : Set Roots) ⊆ Δ) (Tp : V T)
    (φ : A → ℂ) (hinv : ∀ r ∈ AdelicGroupPoints.rationalSubgroup F G, ∀ x, φ (r * x) = φ x)
    (hz : ∀ I : Finset Roots, I ⊂ S → ∀ z, constantTerm F i ν I φ z = 0) :
    relativeTruncation hG hi D hK hρ S Tp φ = constantTerm F i ν S φ := by
  funext x
  unfold relativeTruncation
  rw [Finset.sum_eq_single_of_mem S (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · have hτ (H : V T) : ArthurRelative.tauHat hG hi ν D S S H = 1 := by
      rw [ArthurRelative.tauHat_eq hG hi D _ hS]
      simp
    let P := parabolicRationalSubgroup F (Standard.parabolicHom i ν (S : Set Roots))
    let C := RelativeCosets (F := F) (i := i) (ν := ν) S S
    let q : C := Quotient.mk _ 1
    simp only [Nat.sub_self, pow_zero, one_mul, hτ, Int.cast_one, mul_one]
    rw [tsum_eq_single q]
    · exact Idempotence.constantTerm_parabolicRational_mul hG hi hν hS φ hinv
        ((Idempotence.mem_parabolicRationalImage_iff _ _).mpr
          ((mem_parabolicRationalSubgroup_iff (q.out : P).val).mp (q.out : P).property)) x
    · intro a ha
      exfalso
      apply ha
      induction a using Quotient.inductionOn with
      | h a =>
        apply Quotient.sound
        change QuotientGroup.rightRel (P.subgroupOf P) a 1
        rw [QuotientGroup.rightRel_apply, Subgroup.subgroupOf_self]
        trivial
  · intro I hI hne
    have hsub := Finset.mem_powerset.mp hI
    have hlt : I ⊂ S := ⟨hsub, fun h => hne (Finset.Subset.antisymm hsub h)⟩
    simp only [hz I hlt, zero_mul, tsum_zero, mul_zero]

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Membership on the norm-one group can be tested in the ambient rational image. -/
theorem mem_normOne_parabolic {P : GroupScheme (Spec (CommRingCat.of F))}
    (p : P ⟶ G) (x : normOneSubgroup F G) :
    x ∈ parabolicRationalNormOneSubgroup p ↔ x.val ∈ rationalImage F p := by
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨rationalNormOne F P y, ⟨y, rfl⟩, Subtype.ext hy⟩

/-- A represented eigenrow is a square-integrable inducing form at the full parabolic. -/
theorem eigenrow_top_form (𝓓 : InductionData F G) (fam : StandardParabolicFamily F G)
    {n : ℕ} {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
    {x : Lp ℂ 2 (canonicalMeasure F G)} {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G}
    (hf : RepresentsEigenrow 𝓓 X U x s f) :
    IsSquareIntegrableInducedForm 𝓓.K 𝓓.hmax.1 𝓓.rho 𝓓.hsmooth 𝓓.hcalc
      (fam.p fam.top) (fam.iU fam.top) (fam.l fam.top) (evaluate F G f.val) := by
  let : IsIso (fam.p fam.top) := fam.isIso_topParabolic
  refine isSquareIntegrableInducedForm_of_isIso (fam.isCompatible fam.top).levi 𝓓.hG
    (fam.isUnipotentRadical fam.top) 𝓓.hmax.1 hf.1 ?_ ((Lp.memLp x).ae_eq hf.2.2.1)
  have hincl : canonicalSubgroup F G ≤ canonicalRationalSubgroup F G := le_sup_left
  exact fun a ha => hf.2.1 a (hincl ha)

/-- Absolute integrability of the maximal parabolic cutoff product on the
norm-one quotient, with one threshold for all represented eigenrows. -/
theorem maximalCutoffIntegrability : MaximalCutoffIntegrabilityStatement := by
  intro F _ _ G _ _ _ 𝓓 T i _ ν hi hν D hK hρ hKall hKpos
  obtain ⟨c, hc⟩ := mixedLeviCutoff F G T i ν 𝓓.hG hi hν D hρ 𝓓.K 𝓓.hmax hK hKall hKpos
    𝓓.rho 𝓓.hsmooth 𝓓.hcalc 𝓓.hrho
  refine ⟨c, ?_⟩
  intro Tp hTp n m X Y U W x y s t f g hf hg S hS hcard hz
  let fam := StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
  let P := simpleFinset ν 𝓓.hG hi
  let Q := fam.finsetIndex P
  have hP : (P : Set (characterLattice T)) = simpleRelativeRoots i ν := by
    ext α
    exact mem_simpleFinset 𝓓.hG hi
  have hQ : Q = fam.top := by
    apply Subtype.ext
    change (P : Set (characterLattice T)) ∩ simpleRelativeRoots i ν = simpleRelativeRoots i ν
    rw [hP, Set.inter_self]
  have hle : fam.finsetIndex S ≤ Q := hQ.symm ▸ fam.le_top _
  have hSP : S ⊂ P := ⟨hS, fun h => by
    have he := Finset.Subset.antisymm h hS
    change P.card - S.card = 1 at hcard
    rw [he, Nat.sub_self] at hcard
    contradiction⟩
  have hSΔ : (S : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
    (Finset.coe_subset.mpr hS).trans hP.subset
  let φ := evaluate F G g.val
  let ψ := evaluate F G f.val
  have hφ : IsSquareIntegrableInducedForm 𝓓.K hK.isCompact 𝓓.rho 𝓓.hsmooth 𝓓.hcalc
      (fam.p Q) (fam.iU Q) (fam.l Q) φ := by
    rw [hQ]
    exact eigenrow_top_form 𝓓 fam hg
  have hψ : IsSquareIntegrableInducedForm 𝓓.K hK.isCompact 𝓓.rho 𝓓.hsmooth 𝓓.hcalc
      (fam.p Q) (fam.iU Q) (fam.l Q) ψ := by
    rw [hQ]
    exact eigenrow_top_form 𝓓 fam hf
  have hfin := hc P S (Finset.Subset.refl _) hSP hle φ ψ hφ hψ Tp hTp
  let L := fam.l Q ≫ fam.p Q
  let : IsIso L := by
    dsimp only [L]
    rw [hQ]
    exact fam.isIso_topLevi
  let e := normOnePointsIso (asIso L)
  let p := Standard.parabolicHom i ν (S : Set (characterLattice T))
  let R := fam.intrinsicStandardIndex Q (fam.finsetIndex S) hle
  let r := (fam.intrinsicStandardFamily Q).p R
  have he : ∀ a ∈ parabolicRationalNormOneSubgroup r, e a ∈ parabolicRationalNormOneSubgroup p := by
    intro a ha
    rw [mem_normOne_parabolic] at ha ⊢
    exact map_intrinsicParabolic_mem_rationalImage_standard 𝓓.hG hi hν
      (Finset.Subset.refl P) hS hle ha
  let u (z : normOneSubgroup F G) :=
    Idempotence.cutoffKernel 𝓓.hG hi D hK hρ S Tp φ z.val * conj (ψ z.val)
  have hm : Measurable u := by
    have hκ := Idempotence.cutoffKernel_measurable 𝓓.hG hi hν D hK hρ S Tp φ hg.restrict.1
    exact (hκ.mul (Complex.continuous_conj.measurable.comp hf.restrict.1.1)).comp
      measurable_subtype_coe
  have hu : ∀ b ∈ parabolicRationalNormOneSubgroup p, ∀ z, u (b * z) = u z := by
    intro b hb z
    have hr := (mem_normOne_parabolic p b).mp hb
    have hr' := (Idempotence.mem_parabolicRationalImage_iff (i := i) (ν := ν) S b.val).mpr hr
    simp only [u, Subgroup.coe_mul, Idempotence.cutoffKernel]
    rw [Idempotence.constantTerm_parabolicRational_mul 𝓓.hG hi hν hSΔ φ hg.1.1 hr',
      Idempotence.tauHat_parabolicRational_mul 𝓓.hG hi hν D hK hρ hSΔ hr',
      show ψ (b.val * z.val) = ψ z.val from hf.1.1 _ (rationalImage_le_rationalSubgroup p hr) _]
  refine integrable_out_of_fundamental_bound e _ _ (isDiscrete_parabolicRationalNormOneSubgroup r)
    (isDiscrete_parabolicRationalNormOneSubgroup p) he u hm hu ?_
  have htr := relativeTruncation_eq_constantTerm_of_vanishing 𝓓.hG hi hν D hK hρ hSΔ Tp φ hg.1.1 hz
  have heq (z : normOneSubgroup F (fam.M Q)) :
      u (e z) = leviPairingKernelOf 𝓓.hG hi D hK hρ S P Tp 0
        (relativeTruncation 𝓓.hG hi D hK hρ S Tp φ) ψ
        (AdelicGroupPoints.map F (fam.M Q) G L z.val) 1 := by
    let w := AdelicGroupPoints.map F (fam.M Q) G L z.val
    change Idempotence.cutoffKernel 𝓓.hG hi D hK hρ S Tp φ w * conj (ψ w) = _
    rw [htr]
    simp only [Idempotence.cutoffKernel, leviPairingKernelOf, mul_one, LinearMap.zero_apply,
      Complex.exp_zero]
    rw [tau_eq_tauHat_of_codim_one 𝓓.hG hi hν D hS hP.subset hcard, hP]
    exact mul_right_comm _ _ _
  simp_rw [heq]
  exact hfin

end Langlands.Stabilization.Spectral
