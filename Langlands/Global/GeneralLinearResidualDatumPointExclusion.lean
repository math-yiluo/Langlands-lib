import Langlands.Global.GeneralLinearResidualDatumFixedSection
import Langlands.Global.GeneralLinearResidualDatumPointOrigin

/-! # Excluding fixed sections by a meromorphic two-block value -/
noncomputable section
open NumberField Filter Topology Set CategoryTheory AlgebraicGeometry
open scoped Manifold CategoryTheory.MonObj
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearResidual
open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily AdelicBlockEisensteinGeometry
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open DatumGramContour
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

section Comparison
variable {b : ℕ} {i j : Fin b}
local notation "Z" => (Fin b → ℂ)

/-- Compare with a one-variable continuation by working on the component
of its analytic locus pulled back to the parameter space. -/
private theorem compare_at_zero (g : Z → ℂ) (hg : Differentiable ℂ g)
    (hsm : ∀ c : ℂ, ∀ x, g (c • x) = c * g x)
    {D : Set Z} {H : Z → ℂ} (hH : IsMeromorphicOn 𝓘(ℂ, Z) H D) (hD : 0 ∈ D)
    {R : ℂ → ℂ} (hR : Meromorphic R) (h₀ : AnalyticAt ℂ R 0)
    {t : Z} (ht : g t ≠ 0) (he : ∀ᶠ x in 𝓝 t, R (g x) = H x) : R 0 = H 0 := by
  let A := {z | AnalyticAt ℂ R z}
  have hc : Aᶜ.Countable := by
    simpa [A] using (meromorphicOn_univ.mpr hR).countable_compl_analyticAt_inter
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hA : IsPreconnected A := by
    simpa only [compl_compl] using
      (hc.isPathConnected_compl_of_one_lt_rank hd).isConnected.isPreconnected
  let L := fun z : ℂ => (z / g t) • t
  have hL : Continuous L := by unfold L; fun_prop
  have hgL (z : ℂ) : g (L z) = z := by unfold L; rw [hsm, div_mul_cancel₀ _ ht]
  have hL₀ : L 0 = 0 := by simp [L]
  have hgt : g 0 = 0 := by simpa only [hL₀] using hgL 0
  let U := g ⁻¹' A
  have hu : IsOpen U := (isOpen_analyticAt ℂ R).preimage hg.continuous
  let Ω := connectedComponentIn U 0
  have ho : IsOpen Ω := hu.connectedComponentIn
  have hsub : L '' A ⊆ Ω := by
    apply (hA.image L hL.continuousOn).subset_connectedComponentIn ⟨0,h₀,hL₀⟩
    rintro _ ⟨z,hz,rfl⟩
    exact show g (L z) ∈ A from (hgL z).symm ▸ hz
  have hΩ : (0 : Z) ∈ Ω := hsub ⟨0,h₀,hL₀⟩
  have hlt : Tendsto L (𝓝 (g t)) (𝓝 t) := by
    simpa only [show L (g t) = t by simp [L,div_self ht]] using hL.tendsto (g t)
  obtain ⟨z,hz,he'⟩ := ((hR (g t)).eventually_analyticAt.and
    ((hlt.eventually he.eventually_nhds).filter_mono nhdsWithin_le_nhds)).exists
  have hr : DifferentiableOn ℂ (R ∘ g) Ω := by
    intro x hx
    have ha : AnalyticAt ℂ R (g x) := connectedComponentIn_subset U 0 hx
    exact (ha.differentiableAt.comp x (hg x)).differentiableWithinAt
  obtain ⟨hop,hcl,hh,hl⟩ := isMeromorphicOn_iff.mp hH
  have h₁ : HasLocalDenominators (R ∘ g) Ω Ω := fun x hx =>
    ⟨Ω,ho,isPreconnected_connectedComponentIn,hx,fun _ => 1,R ∘ g,
      differentiableOn_const 1,⟨x,hx,one_ne_zero⟩,hr,fun _ _ => one_mul _⟩
  have h₂ : HasLocalDenominators H D Ω := by
    intro x _
    obtain ⟨W,hw,hwc,hx,h⟩ := hl x
    exact ⟨W,hw,hwc.isPreconnected,hx,h⟩
  have heq := eq_of_hasLocalDenominators ho isPreconnected_connectedComponentIn ho hop
    subset_closure (fun x _ => hcl x) hr.continuousOn hh.continuousOn h₁ h₂
    (hsub ⟨z,hz,rfl⟩) (he'.mono fun _ h _ _ => h) 0 hΩ hΩ hD
  simpa only [Function.comp_apply,hgt] using heq

open private regular_patch from Langlands.Global.GeneralLinearResidualDatumClearedOrigin
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ k, (d k + 1) = a + 1}
local notation "N" => (a + 1)
local notation "Ad" => AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F))
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F N
local notation "J" => blockIndex F N B
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "E" => datumBlockEquiv F a d hd
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

theorem HasSlotExpansion.value (C : DatumGramContour F a d hd) (hij : i < j)
    {v u : Ad → ℂ} (H : HasSlotExpansion F a d hd (Equiv.swap i j) v 0 u)
    (p : Ad) {R : ℂ → ℂ} (hR : Meromorphic R) (h₀ : AnalyticAt ℂ R 0)
    (A : ℝ) (hA : ∀ x : Z, A < (x i).re - (x j).re →
      R (x i - x j) = datumPermutationOperator F B (Equiv.swap i j) v x p) : R 0 = u p := by
  obtain ⟨_,_,_,m,ψ,q,D,_,hD,hq,⟨T,hT'⟩,he⟩ := H
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) :=
    EisensteinLine.finiteDimensional_parameters ((fam).rootPresentation J) (fam).connectedReductive
  obtain ⟨t,_,hreg⟩ := regular_patch C hij (max 0 A) T
  have ht : t i - t j ≠ 0 := by
    have hpos : 0 < (t i - t j).re := by
      rw [Complex.sub_re]
      exact (le_max_left _ _).trans_lt hreg.self_of_nhds.1
    exact fun h => by simp [h] at hpos
  have hm := MainTermOrigin.isMeromorphicInCoordinatesOn_sum_mul_const hq (fun k => ψ k p)
  have hzero : (0 : Z) ∈ (E) ⁻¹' (⋂ _ : Fin m, D) := by
    rw [mem_preimage,map_zero]
    exact mem_iInter.mpr fun _ => hD ⟨0,map_zero _⟩
  have hv := compare_at_zero (fun x : Z => x i - x j) (by fun_prop)
    (fun c x => (mul_sub c (x i) (x j)).symm) (hm.2 b (E)) hzero hR h₀ ht (by
      filter_upwards [hreg] with x hx
      rw [hA x ((le_max_right _ _).trans_lt hx.1),hT' x hx.2]
      simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul])
  simpa only [he,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hv
end Comparison

/-- When the input value is nonzero, some continuation of the integral
from a right half-plane is regular at zero with a different value. -/
def ExcludesFixedValue (I : ℂ → ℂ) (x : ℂ) : Prop :=
  x ≠ 0 → ∃ R : ℂ → ℂ, Meromorphic R ∧ AnalyticAt ℂ R 0 ∧ R 0 ≠ x ∧
    ∃ A : ℝ, ∀ z : ℂ, A < z.re → R z = I z

theorem ExcludesFixedValue.transport {I I' : ℂ → ℂ} {x x' : ℂ}
    (h : ExcludesFixedValue I x) (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z)
    (hx : x' = g 0 * x) (hi : ∀ z, I' z = g z * I z) : ExcludesFixedValue I' x' := by
  subst x'
  intro hn
  obtain ⟨R,hR,h₀,hr,A,hA⟩ := h (right_ne_zero_of_mul hn)
  exact ⟨fun z => g z * R z, Meromorphic.mul (fun z => (hg z).meromorphicAt) hR,
    (hg 0).mul h₀, fun he => hr (mul_left_cancel₀ (left_ne_zero_of_mul hn) he),
    A, fun z hz => (congrArg (g z * ·) (hA z hz)).trans (hi z).symm⟩

open AdelicBlockParabolic PrimitiveAdelicHeight GeneralLinearIntertwiningLevi
open CuspidalPairEisenstein AdelicBlockScalarSections AdelicBlockDeterminantCharacter
variable {F : Type} [Field F] [NumberField F]

/-- Test a section on the Levi at equal ranks. Only nonzero evaluations
need to be separated from the continued value. -/
def HasBlockSwapPointExclusion (F : Type) [Field F] [NumberField F] (r : ℕ)
    (φ : AdelicGL F (r + r + 2) → ℂ) : Prop :=
  ∀ (z : FullLevi F (blockShape r r))
    (g : AdelicGroupPoints F (groupScheme (Fin (r + r + 2)) (CommRingCat.of F))),
    adelicHomeomorph F (r + r + 2) g = (blockShape r r).leviEmbedding (Adeles F) z →
    ExcludesFixedValue (blockSwapPointIntegral F r r φ g) (blockSwapSchemeSection F r r φ g)

variable [CompactSpace (AdeleQuotient F)]

private theorem levi_exclusion {r t : ℕ} {U : CuspidalOperatorRealization F r}
    {V : CuspidalOperatorRealization F t}
    (hs : ∀ (a : ℕ) (T : CuspidalOperatorRealization F a), IsTrivialOnSplitCentre T →
      ∀ ψ, IsSection T (dualRealization T) ψ → HasBlockSwapPointExclusion F a ψ)
    (hU : IsTrivialOnSplitCentre U)
    (hc : (⟨r,U.isoClass⟩ : PositiveRankCuspidalClass F) = ⟨t,V.isoClass⟩)
    {φ : AdelicGL F (r + t + 2) → ℂ} (hφ : IsSection U (dualRealization V) φ)
    {z z' : FullLevi F (blockShape r t)}
    (h₀ : HEq (z (1 : Fin 2)) (z' (0 : Fin 2))) (h₁ : HEq (z (0 : Fin 2)) (z' (1 : Fin 2))) :
    ExcludesFixedValue (fun s => (leviHalfCharacter F (blockShape r t) z : ℂ)⁻¹ *
      blockSwapLeviIntegral F r t φ z s) (normalizedSlice F (blockShape r t) φ 1 z') := by
  have he : r = t := congrArg PositiveRankCuspidalClass.rankIndex hc
  subst t
  have heq : U = V := by
    have he := cuspidalOperatorMultiplicityOne F r U V
      ((PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff U V).mp hc)
    have hex {X Y : CuspidalOperatorRealization F r} (h : X.realization = Y.realization) :
        X = Y := by
      cases X; cases Y; simp only at h; subst_vars; rfl
    exact hex he
  subst V
  obtain ⟨g,hg,he⟩ := exists_blockSwap_normalizedLevi_eq F r hφ h₀ h₁
  apply (hs r U hU φ hφ z' g hg).transport (fun s =>
    (leviHalfCharacter F (blockShape r r) z' : ℂ)⁻¹ *
      Complex.exp (-(s * blockSwapLineTargetHeight F r r g)))
  · intro s
    exact analyticAt_const.mul (analyticAt_id.mul analyticAt_const).neg.cexp
  · dsimp only [blockSwapSchemeSection,normalizedSlice]
    rw [hg,Subgroup.coe_one,mul_one,zero_mul,neg_zero,Complex.exp_zero,mul_one]
  · intro s
    rw [he,blockSwapIntertwiningOperatorOnLine_eq_exp_mul,blockSwapPointIntegral,mul_assoc]

open private shape_eq from Langlands.Global.GeneralLinearResidualDatumImageSection
open private separate_reordered outer_input outer_output from
  Langlands.Global.GeneralLinearResidualDatumLeviOrigin
variable {k n : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = n + 1)
variable (j : ℕ) (h : j + 1 < k)
local notation "N" => (n + 1)
local notation "B" => CuspidalBlockInduction.blockShape hm
local notation "i₀" => (Fin.mk j (Nat.lt_of_succ_lt h) : Fin k)
local notation "i₁" => (Fin.mk (j + 1) h : Fin k)
local notation "τ" => Equiv.swap i₀ i₁

/-- It suffices to exclude a fixed value on the Levi for the ordinary
two-block integral attached to one repeated cuspidal realization. -/
theorem hasNoFixedSection_of_point_exclusion
    (hs : ∀ (a : ℕ) (T : CuspidalOperatorRealization F a), IsTrivialOnSplitCentre T →
      ∀ ψ, IsSection T (dualRealization T) ψ → HasBlockSwapPointExclusion F a ψ) :
    HasNoFixedSection F n m hm i₀ i₁ := by
  intro T hT hc v hv hex
  obtain ⟨C,_,_⟩ := exists_datumGramContour_coroot F n m hm hT hv
  let φ := v ∘ (adelicHomeomorph F N).symm
  have hev : φ ∘ adelicHomeomorph F N = v :=
    funext fun p => congrArg v ((adelicHomeomorph F N).symm_apply_apply p)
  have he : (B).permute (τ).symm = B := shape_eq (hd := hm) (w := τ)
    (fun i => congrArg PositiveRankCuspidalClass.rankIndex (hc ((τ) i) i))
  have hm' := DatumGramContour.mem_datumAutomorphicSpace hT hv
  funext p
  change v p = 0
  by_contra hp
  obtain ⟨x,Y,k',c,hc',hXY,hin,hout⟩ := exists_normalizedCompact F B τ he hm' p
  let l : standardCompact F N := ⟨adelicEquiv F N k'.val, k'.property⟩
  obtain ⟨M,z,z',h₀,h₁,hx,hy,hz,hz'⟩ := separate_reordered hm j h hXY
  have hψ := adjacentOuterSection_isSection hm j h M h₀ h₁ l (T := T) hv
  have hval := levi_exclusion hs (hT i₀) (hc i₀ i₁) hψ hz hz'
  let b := (leviHalfCharacter F B M : ℂ)⁻¹
  rw [hev, hy, outer_input hm j h] at hin
  have hn := mul_ne_zero hc' hp
  rw [hin] at hn
  obtain ⟨R,hR,hr,hr₀,A,hA⟩ := hval (right_ne_zero_of_mul hn)
  have heq := hex.value C (show i₀ < i₁ from Nat.lt_succ_self _)
    p (R := fun t => c⁻¹ * (b * R t))
    ((Meromorphic.const _).mul ((Meromorphic.const _).mul hR))
    (analyticAt_const.mul (analyticAt_const.mul hr)) A (by
      intro s hs'
      have ho := (hout s).trans (outer_output hm j h hm' x k' M z hx s)
      rw [hev] at ho
      rw [hA _ (by rwa [Complex.sub_re])]
      exact (congrArg (c⁻¹ * ·) ho.symm).trans (inv_mul_cancel_left₀ hc' _))
  apply hr₀
  apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
  exact (show b * R 0 = c * v p by rw [← heq,mul_inv_cancel_left₀ hc']).trans hin

end Langlands.Global.GeneralLinearResidual
