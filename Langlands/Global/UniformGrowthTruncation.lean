import Langlands.Global.AdelicNormOneUniformGrowthFamily
import Langlands.Global.ArthurTruncationLinearL2Bound
import Langlands.Global.AdelicGroupHaarMeasure

/-! Continuous linear truncation on a fixed space of functions of uniform growth. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj ContDiff
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Global.ArthurTruncation

open AdelicGroupPoints ArthurParabolicSpaces

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) {d e N : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} (atlas : NormOneLieAtlas F G hs e)
  (hcalc : AdelicDifferentialCommutator F G hs) (rho : MatrixRepresentation G (Fin N))
  (hN : 0 < N) (hrho : IsClosedSubgroup rho) (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "W" => UniformGrowthFrechetSpace F G rho hs hcalc hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun F G rho hs hcalc hN hrho R L
local notation "trunc" => normOneTruncation hG hi D hK hρ

/-- A continuous linear map realizes Arthur truncation when its values are represented
almost everywhere by the truncations of the norm-one restrictions. -/
def RealizesUniformGrowthTruncation (Tp : V T) (B : W →L[ℂ] Lp ℂ 2 m) : Prop :=
  ∀ f : W, (B f : Q → ℂ) =ᵐ[m] fun q => trunc Tp (fun x => value f x) q.out

omit [IsAffineHom G.X.hom] in
private theorem level_smooth (ho : IsOpen (L : Set (FiniteAdelicGroupPoints F G)))
    (hc : IsCompact (L : Set (FiniteAdelicGroupPoints F G))) (f : W) :
    IsNormOneCr atlas ∞ L hc (fun x => value f x) := by
  obtain ⟨⟨K₀, hK₀, _, hsmooth⟩, _⟩ := compactGrowthFamilyNormOne atlas hcalc rho hN hrho R L
    {f} ho isCompact_singleton
  have h := hsmooth f rfl
  refine ⟨h.1, ?_, h.2.2⟩
  intro k x
  exact congrArg (fun a : FinitePlotSmoothRationalFunctions F G => evaluate F G a.val x.val)
    ((f : uniformGrowthLevelSubmodule F G rho hs hcalc R L).property.1 k.val k.property)

include hν in
private theorem truncation_linear (Tp : V T) :
    ∃ B : W →ₗ[ℂ] (Q → ℂ), ∀ (f : W) (q : Q), B f q = trunc Tp (fun x => value f x) q.out := by
  let u : W → Q → ℂ := fun f q => trunc Tp (fun x => value f x) q.out
  have hcont (f : W) : Continuous (value f) :=
    (f : uniformGrowthLevelSubmodule F G rho hs hcalc R L).val.val.property
  have hinv (f : W) : IsLeftInvariantUnder F G (rationalSubgroup F G) (value f) := by
    rintro _ ⟨r, rfl⟩ g
    exact evaluate_rational_mul F G _ r g
  have hsub (f g : W) : u (f - g) = u f - u g := by
    funext q
    have he : value (f - g) = fun x => value f x - value g x := by
      funext x
      simp only [← UniformGrowthFrechetSpace.evalCLM_apply, map_sub]
    unfold u
    rw [he]
    exact normOneTruncation_sub hG hi hν D hK hρ Tp (hcont f) (hcont g) (hinv f) (hinv g) q.out
  have hadd (f g : W) : u (f + g) = u f + u g := by
    have h := hsub (f + g) g
    rw [add_sub_cancel_right] at h
    exact (sub_eq_iff_eq_add.mp h.symm)
  refine ⟨{ toFun := u, map_add' := hadd, map_smul' := ?_ }, fun _ _ => rfl⟩
  intro c f
  funext q
  have he : value (c • f) = fun x => c * value f x := by
    funext x
    simp only [← UniformGrowthFrechetSpace.evalCLM_apply, map_smul, smul_eq_mul]
  change trunc Tp (fun x => value (c • f) x) q.out = c * trunc Tp (fun x => value f x) q.out
  rw [he, normOneTruncation_restrict hG hi D hK hρ hν Tp (fun x => c * value f x),
    normOneTruncation_restrict hG hi D hK hρ hν Tp (value f), truncation_const_mul]

include hν atlas in
/-- At every sufficiently regular truncation parameter the norm-one restriction
followed by truncation is continuous linear from the uniform-growth Fréchet space to `L²`. -/
theorem exists_uniformGrowthTruncation (ho : IsOpen (L : Set (FiniteAdelicGroupPoints F G)))
    (hc : IsCompact (L : Set (FiniteAdelicGroupPoints F G))) :
    ∃ c : ℝ, ∀ Tp : V T, (∀ β ∈ simpleRelativeRoots i ν, c < eval T β Tp) →
      ∃ B : W →L[ℂ] Lp ℂ 2 m,
        RealizesUniformGrowthTruncation hG hi D hK hρ hcalc rho hN hrho R L Tp B := by
  classical
  obtain ⟨c, h⟩ := exists_normOneTruncation_eLpNorm_le atlas hG hi hν D hK hρ rho
    (Measure.haar : Measure A₁) inferInstance hN hrho
  refine ⟨c, fun Tp hTp => ?_⟩
  obtain ⟨ops, C, hC, hbound⟩ := h {Tp}
    (fun _ _ => by rw [Set.image_singleton]; exact bddAbove_singleton)
    (fun _ ht => by rw [Set.mem_singleton_iff.mp ht]; exact hTp) L hc ho R
  choose a ha using fun X : NormOneDifferentialWord e =>
    exists_norm_normOneDifferential_le_weightedDerivative atlas hcalc rho hN hrho R L X
  let w := fun X => weightedDerivativeCLM F G rho hs hcalc hN hrho R L (a X)
  let b := fun f : W => C * ∑ X ∈ ops, ‖w X f‖
  obtain ⟨B, hB⟩ := truncation_linear hG hi hν D hK hρ hcalc rho hN hrho R L Tp
  have key (f : W) : MemLp (B f) 2 m ∧ eLpNorm (B f) 2 m ≤ ENNReal.ofReal (b f) := by
    rw [funext (hB f)]
    exact hbound (fun x => value f x) (level_smooth atlas hcalc rho hN hrho R L ho hc f)
      (fun X => ‖w X f‖) (fun _ _ => norm_nonneg _) (fun X _ y => ha X f y) Tp rfl
  let P : W →ₗ[ℂ] Lp ℂ 2 m := {
    toFun := fun f => (key f).1.toLp (B f)
    map_add' := by
      intro f g
      apply Lp.ext
      exact (key (f + g)).1.coeFn_toLp.trans (by
        rw [map_add]
        exact ((Lp.coeFn_add _ _).trans ((key f).1.coeFn_toLp.add (key g).1.coeFn_toLp)).symm)
    map_smul' := by
      intro r f
      apply Lp.ext
      exact (key (r • f)).1.coeFn_toLp.trans (by
        rw [map_smul]
        exact ((Lp.coeFn_smul r _).trans ((key f).1.coeFn_toLp.const_smul r)).symm) }
  refine ⟨⟨P, continuous_of_continuousAt_zero P ?_⟩, fun f => ?_⟩
  · have hb : Continuous b := continuous_const.mul (continuous_finsetSum _ fun X _ =>
      (w X).continuous.norm)
    have hb0 : b 0 = 0 := by simp [b]
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun f => norm_nonneg _) (fun f => ?_) (hb0 ▸ hb.tendsto 0)
    change ‖(key f).1.toLp (B f)‖ ≤ b f
    rw [Lp.norm_toLp]
    have hbf : 0 ≤ b f := mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    exact (ENNReal.toReal_le_toReal (key f).1.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top).mpr (key f).2
      |>.trans (le_of_eq (ENNReal.toReal_ofReal hbf))
  · exact (key f).1.coeFn_toLp.trans (Eventually.of_forall (hB f))

end Langlands.Global.ArthurTruncation
