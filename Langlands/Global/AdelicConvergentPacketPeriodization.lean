import Langlands.Global.AdelicShiftedEisensteinWavePacket
import Langlands.Global.AdelicParabolicPacketUnfolding
import Langlands.Global.AdelicParabolicConstantTermGrowth
import Langlands.Global.AdelicEisensteinGlobalMajorant
import Langlands.Global.AdelicStandardParabolicIwasawa

/-! # The shifted Eisenstein packet as an actual automorphic periodization -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions RepresentationGrowth
  RealTorusSpace Langlands.Group.RelativeWeylIndexing

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
  StandardParabolicFamily.closedU

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p J) K)
  {n : ℕ}

local notation "A" => AdelicGroupPoints F G
local notation "P" => fam.P J
local notation "p" => fam.p J
local notation "W" => (Fin n → ℝ)
local notation "S" => parabolicQuotientSubgroup F p (fam.iU J) (fam.l J)
local notation "U" => SubgroupFunctor.range (fam.iU J ≫ p)
local notation "AU" => AdelicSubgroupPoints.adelicPoints F G U

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- A jointly continuous family of rationally invariant functions is a family
of continuous rational functions. -/
theorem exists_continuousRationalFamily {X : Type*} [TopologicalSpace X] {f : X → A → ℂ}
    (hinv : ∀ t, IsLeftInvariantUnder F G (rationalSubgroup F G) (f t))
    (hc : Continuous fun z : X × A => f z.1 z.2) :
    ∃ E : X → ContinuousRationalFunctions F G,
      (∀ t, evaluate F G (E t) = f t) ∧ Continuous fun z : X × A => evaluate F G (E z.1) z.2 :=
  ⟨fun t => ⟨⟨f t, fun q x => hinv t _ ⟨q, rfl⟩ x⟩,
    hc.comp (continuous_const.prodMk continuous_id)⟩, fun _ => rfl, hc⟩

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- A continuous rationally invariant function is a continuous rational
function. -/
theorem exists_continuousRational {f : A → ℂ}
    (hinv : IsLeftInvariantUnder F G (rationalSubgroup F G) f) (hc : Continuous f) :
    ∃ V : ContinuousRationalFunctions F G, evaluate F G V = f :=
  ⟨⟨⟨f, fun q x => hinv _ ⟨q, rfl⟩ x⟩, hc⟩, rfl⟩

/-- A function invariant under the parabolic quotient subgroup is invariant
under the adelic points of the unipotent radical. -/
theorem radicalInvariant_of_parabolicQuotient {f : A → ℂ}
    (hf : IsLeftInvariantUnder F G S f) (u : AU) (g : A) : f (u.val * g) = f g := by
  obtain ⟨v, hv⟩ := AdelicSubgroupPoints.adelicRangeMap_surjective F (fam.iU J ≫ p) u
  have hv' : map F (fam.U J) G (fam.iU J ≫ p) v = u.val := congrArg Subtype.val hv
  exact hf u.val (Subgroup.mem_sup_left ⟨v, hv'⟩) g

set_option maxHeartbeats 1000000 in
/-- In the region of locally uniform absolute convergence the defining
Eisenstein series and its shifted packet give continuous rationally
invariant functions. The packet also equals the periodization of the
Mellin-weighted section, which is invariant under the adelic radical
and the rational parabolic. -/
theorem exists_convergentShiftedPacket_periodization
    (φ : A → ℂ) (hφc : Continuous φ) (hφ : IsLeftInvariantUnder F G S φ)
    (σ : ComplexCharacterParameter F P) (e : W →ₗ[ℝ] RealCharacterParameter F P)
    (dτ : Measure W) (b : W → ℂ) (hb : Integrable b dτ)
    (hmajorant : ∀ C : Set A, IsCompact C →
      ∃ u : ParabolicRationalCosets F p → ℝ, Summable u ∧
        ∀ a g, g ∈ C → ‖hK.eisensteinTerm φ σ g a‖ ≤ u a) :
    let f := hK.mellinWeightedSection φ σ e dτ b
    Continuous f ∧ IsLeftInvariantUnder F G (rationalImage F p) f ∧
      (∀ u : AU, ∀ g, f (u.val * g) = f g) ∧
      ∃ (E : W → ContinuousRationalFunctions F G) (V : ContinuousRationalFunctions F G),
        (∀ t, evaluate F G (E t) = hK.eisensteinSeries φ (σ + imaginaryParameter F P (e t))) ∧
        Continuous (fun z : W × A => evaluate F G (E z.1) z.2) ∧
        (∀ g, evaluate F G V g = ∫ t, b t * evaluate F G (E t) g ∂dτ) ∧
        evaluate F G V = parabolicRationalPeriodization p f := by
  classical
  intro f
  let : Countable (rationalSubgroup F G) := EisensteinConstantTerm.countable_rationalSubgroup_ambient
  let : Countable (ParabolicRationalCosets F p) := inferInstance
  let hU := fam.isUnipotentRadical J
  let hL := (fam.isCompatible J).levi
  have hf : IsLeftInvariantUnder F G S f :=
    hK.mellinWeightedSection_isLeftInvariantUnder_parabolicQuotient (fam.iU J) (fam.l J)
      hU.1.isUnipotent hφ σ e dτ b
  have hEc := hK.continuous_eisensteinSeries_alongShift φ hφc σ e hmajorant
  have hEinv (t : W) : IsLeftInvariantUnder F G (rationalSubgroup F G)
      (hK.eisensteinSeries φ (σ + imaginaryParameter F P (e t))) :=
    eisensteinSeries_leftRationalInvariant hK hφ hU hL _
  have hVin : IsLeftInvariantUnder F G (rationalSubgroup F G)
      (hK.shiftedEisensteinWavePacket φ σ e dτ b) :=
    hK.shiftedEisensteinWavePacket_leftRationalInvariant (fam.iU J) (fam.l J)
      hφ hU hL σ e dτ b
  obtain ⟨E, hE, hEcont⟩ := exists_continuousRationalFamily
    (f := fun t => hK.eisensteinSeries φ (σ + imaginaryParameter F P (e t))) hEinv hEc
  obtain ⟨V, hV⟩ := exists_continuousRational hVin
    (hK.continuous_shiftedEisensteinWavePacket φ hφc σ e dτ b hb hmajorant)
  refine ⟨hK.continuous_mellinWeightedSection φ hφc σ e dτ b hb,
    fam.isLeftInvariantUnder_rationalImage_of_le le_rfl hf,
    fam.radicalInvariant_of_parabolicQuotient J hf, E, V, hE, hEcont, fun g => ?_, ?_⟩
  · rw [hV]
    simp only [hE]
    rfl
  · funext g
    obtain ⟨u, hsum, hu⟩ := hmajorant {g} isCompact_singleton
    rw [hV, hK.shiftedEisensteinWavePacket_eq_tsum_mellinWeightedSection φ σ e dτ b hb g
      (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => hu a g (mem_singleton g)))]
    rfl

set_option maxHeartbeats 1000000 in
/-- A sufficiently regular base parameter gives both locally uniform
coset majorants and one polynomial adelic height bound for its whole
imaginary translate. -/
theorem exists_shiftedEisensteinMajorants [Fintype (relativeWeylGroup fam.i)]
    [Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
    {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    {φ : A → ℂ} (hφ : IsLeftInvariantUnder F G S φ)
    (hg : HasModerateGrowthFunction F G rho φ) :
    ∃ R : ℝ, ∀ σ, (fam.rootPresentation J).IsRegularParameter
        (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1
        fam.maximalSplit.isSplitSubtorus.1 R σ →
      (∀ C : Set A, IsCompact C →
        ∃ u : ParabolicRationalCosets F p → ℝ, Summable u ∧
          ∀ a g, g ∈ C → ‖hK.eisensteinTerm φ σ g a‖ ≤ u a) ∧
      ∃ (B d : ℝ), 0 ≤ B ∧ 0 ≤ d ∧
        ∀ ξ g, ‖hK.eisensteinSeries φ (σ + imaginaryParameter F P ξ) g‖ ≤
          B * adelicHeight F G rho g ^ d := by
  let : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  obtain ⟨R, hR⟩ := eisensteinGlobalMajorant F G P (fam.M J) (fam.U J) (fam.A J)
    p (fam.iU J) (fam.l J) (fam.a J) (fam.rootPresentation J)
    (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
    fam.connectedReductive (fam.isUnipotentRadical J) hK rho hN hrho φ hφ hg
  refine ⟨R, fun σ hσ => ?_⟩
  obtain ⟨u, d, hu, hu₀, hd, hbound⟩ := hR σ hσ
  refine ⟨?_, ∑' a, u a, d, tsum_nonneg hu₀, hd, ?_⟩
  · intro C hC
    obtain ⟨B, hB⟩ := (hC.image (continuous_adelicHeight F G rho hN)).bddAbove
    let c := max B 1
    refine ⟨fun a => u a * c ^ d, hu.mul_right _, fun a g hgC => (hbound g a).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (zero_le_one.trans (one_le_adelicHeight F G rho hN g))
      ((hB ⟨g, hgC, rfl⟩).trans (le_max_left _ _)) hd) (hu₀ a)
  · intro ξ g
    rw [← tsum_mul_right]
    exact hK.norm_eisensteinSeries_alongShift_le φ σ ξ g
      (hu.mul_right (adelicHeight F G rho g ^ d)) (hbound g)

end Langlands.Global.StandardParabolicFamily
