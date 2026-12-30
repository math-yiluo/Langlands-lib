import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalConvergence
import Langlands.Representation.RealReductive.WhittakerSplitDerivatives
import Langlands.Representation.RealReductive.InductionInStagesSections
import Langlands.Representation.RealReductive.HilbertSmoothIntegral
import Langlands.Representation.RealReductive.LanglandsClassification.StandardLeviIwasawa
import Langlands.Representation.RealReductive.MinimalParabolicZeroLeviCompact
import Langlands.Analysis.OneParameterExponential

/-! # Uniform control of derived Whittaker functionals by compact translates -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.RealReductive.ParabolicPair HilbertSmooth
open Langlands.Analysis.OneParameter Module Filter
open scoped _root_.Topology
open private zeroLeviSplitProjection_of_mem from Langlands.Representation.RealReductive.ZeroLeviMinimalPair

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {B P : ParabolicPair R}

namespace DerivedWhittaker

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem lift_simple (hmin : B.IsMinimal) (f : B.StandardFace P.oppositePair)
    {β : Dual ℝ (B.zeroLeviMinimalPair P hmin f.splitPart_le).splitPart}
    (hb : β ∈ (B.zeroLeviMinimalPair P hmin f.splitPart_le).simpleRestrictedRoots) :
    β.comp (B.zeroLeviSplitProjection P hmin f.splitPart_le) ∈ B.simpleRestrictedRoots := by
  let pr := B.zeroLeviSplitProjection P hmin f.splitPart_le
  let H := Submodule.inclusion (show P.splitPart ≤ B.splitPart from f.splitPart_le) P.regularElement
  have hnp (α : Dual ℝ B.splitPart) (ha : α ∈ B.positiveRoots) : α H ≤ 0 := by
    have h : 0 ≤ α (-H) := f.regular_mem α ha
    rwa [map_neg, neg_nonneg] at h
  have h := (zeroLeviMinimalPositiveRoots B P hmin f.splitPart_le (β.comp pr)).mpr ⟨β, hb.1, rfl⟩
  refine ⟨h.1, fun γ hg δ hd he => ?_⟩
  have hz : γ H + δ H = 0 := by
    rw [← LinearMap.add_apply, ← he]
    exact h.2
  obtain ⟨γ', hg', eg⟩ := (zeroLeviMinimalPositiveRoots B P hmin f.splitPart_le γ).mp
    ⟨hg, show γ H = 0 by linarith [hnp γ hg, hnp δ hd]⟩
  obtain ⟨δ', hd', ed⟩ := (zeroLeviMinimalPositiveRoots B P hmin f.splitPart_le δ).mp
    ⟨hd, show δ H = 0 by linarith [hnp γ hg, hnp δ hd]⟩
  apply hb.2 γ' hg' δ' hd'
  rw [← eg, ← ed] at he
  ext Y
  have he' := DFunLike.congr_fun he (⟨Y, Y.property.1⟩ : B.splitPart)
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, zeroLeviSplitProjection_of_mem] using he'

private theorem kan (hP : P.IsMinimal) (g : G) :
    ∃ (k : R.maximalCompact) (H : P.splitPart) (n : P.nilradicalSubgroup),
      g = (k : G) * R.exp ⟨H, P.splitPart_le H.property⟩ * n := by
  obtain ⟨z, hz, n, hn, he⟩ := P.exists_eq_mul_of_mem_inducingSubgroup (P.inducingPart g).property
  let m := P.zeroLeviPart ⟨z, hz⟩
  have hm := P.mem_maximalCompact_of_mem_zeroLeviSubgroup hP m.property
  refine ⟨P.compactPart g * ⟨m, hm⟩, P.splitCoord ⟨z, hz⟩, ⟨n, hn⟩, ?_⟩
  change g = (P.compactPart g : G) * (m : G) * (P.splitPartExp (P.splitCoord ⟨z, hz⟩) : G) * n
  rw [mul_assoc _ (m : G), P.zeroLeviPart_mul_splitPartExp]
  change g = (P.compactPart g : G) * z * n
  rw [mul_assoc, he, P.compactPart_mul_inducingPart]

variable [MeasurableSpace G] {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω η : Dual ℂ σ.Space}

local notation "M" => P.zeroLevi
local notation "V" => HilbertSmooth P.zeroLevi σ
local notation "ρ" => action P.zeroLevi σ
local notation "𝔪" => P.zeroLevi.lieAlgebra

private def functional (L : Dual ℂ σ.Space) : Dual ℂ V :=
  L.comp (derivative P.zeroLevi σ []).toLinearMap

private theorem continuous_functional (hw : SmoothWhittaker c χ σ ω) :
    Continuous (functional (P := P) (σ := σ) ω) := by
  obtain ⟨T, g, hg⟩ := HilbertSmooth.exists_factor P.zeroLevi σ ω hw.continuous
  have hc : Continuous (fun x : V => g (fun w => derivative M σ w.val x)) :=
    g.continuous.comp (continuous_pi fun w => (derivative M σ w.val).continuous)
  exact hc.congr fun x => (hg x).symm

private theorem char_path (hc : GenericCell B P c χ) (hw : SmoothWhittaker c χ σ ω)
    (X : 𝔪) (hx : (X : 𝔸) ∈ B.nilradical) :
    ∃ z : ℂ, (functional (P := P) (σ := σ) ω).comp (operator M σ X) =
        z • functional (P := P) (σ := σ) ω ∧
      ∀ n : U, (n : G) = c.long * ((M).exp X : G) * c.long⁻¹ → χ n ≠ 1 → z ≠ 0 := by
  let W := functional (P := P) (σ := σ) ω
  let a (t : ℝ) : U := ⟨c.long * ((M).exp (t • X) : G) * c.long⁻¹, (hc.radical _).mpr (by
    rw [P.coe_zeroLevi_exp]
    exact B.exp_mem_nilradicalSubgroup (B.nilradical.smul_mem t hx))⟩
  have ha : Continuous a := by
    have he := (M).continuous_exp.comp (show Continuous (fun t : ℝ => t • X) from
      continuous_id.smul continuous_const)
    exact (continuous_const.mul (continuous_subtype_val.comp he) |>.mul continuous_const).subtype_mk _
  have ha0 : a 0 = 1 := Subtype.ext (by simp [a, (M).exp_zero])
  have hadd (s t : ℝ) : a (s+t) = a s * a t := by
    apply Subtype.ext
    simp only [a, (M).exp_add_smul, Subgroup.coe_mul]
    group
  obtain ⟨z, hz, -⟩ := exists_exp_of_continuous_add_mul (fun t => (χ (a t) : ℂ))
    (hc.continuous.comp ha) (by simp [ha0]) (fun s t => by simp [hadd])
  refine ⟨z, ?_, ?_⟩
  · ext x
    have h₁ : HasDerivAt (fun t : ℝ => W (ρ ((M).exp (t • X)) x)) (W (operator M σ X x)) 0 := by
      apply hasDerivAt_iff_tendsto_slope.mpr
      refine (((continuous_functional hw).tendsto _).comp (tendsto_action M σ X x)).congr'
        (Eventually.of_forall fun t => ?_)
      simp only [Function.comp_apply, slope_def_module, sub_zero, zero_smul, (M).exp_zero, map_one,
        Module.End.one_apply, LinearMap.map_smul_of_tower, map_sub, W]
    have h₂ : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • z)) z 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) z 0
    have he : (fun t : ℝ => W (ρ ((M).exp (t • X)) x)) =
        fun t => NormedSpace.exp (t • z) * W x := by
      funext t
      rw [← hz]
      exact hw.equivariant _ (a t) rfl _ (toSmooth M σ x).property
    rw [he] at h₁
    exact h₁.unique (h₂.mul_const (W x))
  · intro n hn hne he
    apply hne
    have han : a 1 = n := Subtype.ext (by simpa only [a, one_smul] using hn.symm)
    apply Units.ext
    rw [← han, hz, he, smul_zero, NormedSpace.exp_zero, Units.val_one]

omit [MeasurableSpace G] in
private theorem derived_mem (h : η.comp (smoothVectorsFrechet M σ.toFrechet).subtype ∈
    Submodule.span ℂ (Set.range fun w : List 𝔪 =>
      ω.comp (iteratedLieDerivativeSmooth (R := M) (π := σ.toFrechet) w))) :
    functional (P := P) (σ := σ) η ∈ Submodule.span ℂ
      (Set.range fun w => (functional (P := P) (σ := σ) ω).comp (word M σ w)) := by
  let S := Submodule.span ℂ (Set.range fun w =>
    (functional (P := P) (σ := σ) ω).comp (word M σ w))
  suffices hp : ∀ l ∈ Submodule.span ℂ (Set.range fun w : List 𝔪 =>
        ω.comp (iteratedLieDerivativeSmooth (R := M) (π := σ.toFrechet) w)),
      l.comp (toSmooth M σ).toLinearMap ∈ S from hp _ h
  intro l hl
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨w, rfl⟩ := hl
    apply Submodule.subset_span
    refine ⟨w, ?_⟩
    ext x
    exact congrArg ω (word_val M σ w x)
  | zero => simp
  | add _ _ _ _ h k => rw [LinearMap.add_comp]; exact S.add_mem h k
  | smul z _ _ h => rw [LinearMap.smul_comp]; exact S.smul_mem z h

omit [MeasurableSpace G] in
private theorem continuous_span (D : Module.End ℂ V)
    (h : D ∈ Submodule.span ℂ (Set.range (word M σ))) : Continuous D := by
  induction h using Submodule.span_induction with
  | mem D h =>
    obtain ⟨w, rfl⟩ := h
    induction w with
    | nil => exact continuous_id
    | cons X w ih => exact (continuous_operator M σ X).comp ih
  | zero => exact continuous_const
  | add _ _ _ _ h k => exact h.add k
  | smul z _ _ h => exact continuous_const.smul h

omit [MeasurableSpace G] in
private theorem exp_inclusion {Q : ParabolicPair P.zeroLevi}
    (hQ : Q.nilradical ≤ B.nilradical) (n : Q.nilradicalSubgroup) :
    ((n : P.zeroLeviSubgroup) : G) ∈ B.nilradicalSubgroup := by
  obtain ⟨Y, hy⟩ := Q.nilradicalExpHomeomorph.surjective n
  have hle : Q.nilradical ≤ (M).lieAlgebra.toSubmodule :=
    iSup₂_le fun _ _ _ h => (Q.mem_rootSpace.mp h).1
  let X : 𝔪 := ⟨Y, hle Y.property⟩
  have he : (M).exp X = (n : P.zeroLeviSubgroup) := congrArg Subtype.val hy
  rw [← he, P.coe_zeroLevi_exp]
  exact B.exp_mem_nilradicalSubgroup (hQ Y.property)

/-- The change of vector needed for a derived Whittaker functional is a compact
conjugate of a single continuous endomorphism of the smooth representation. -/
theorem compact_transfer (hc : GenericCell B P c χ) (hw : SmoothWhittaker c χ σ ω)
    (he : SmoothWhittaker c χ σ η) (h : η.comp (smoothVectorsFrechet M σ.toFrechet).subtype ∈
      Submodule.span ℂ (Set.range fun w : List 𝔪 =>
        ω.comp (iteratedLieDerivativeSmooth (R := M) (π := σ.toFrechet) w))) :
    ∃ D : Module.End ℂ V, Continuous D ∧ ∀ m : P.zeroLeviSubgroup,
      ∃ k : P.zeroLevi.maximalCompact, ∀ x : V,
        η (σ.action m⁻¹ (derivative M σ [] x)) =
          ω (σ.action m⁻¹ (derivative M σ [] (ρ k (D (ρ (k : P.zeroLeviSubgroup)⁻¹ x))))) := by
  obtain ⟨f⟩ := hc.standard
  let Q := B.zeroLeviMinimalPair P hc.minimal f.splitPart_le
  have hQ : Q.nilradical ≤ B.nilradical :=
    zeroLeviMinimalPair_nilradical_le (P := P) hc.minimal f.splitPart_le
  let W := functional (P := P) (σ := σ) ω
  let L := functional (P := P) (σ := σ) η
  have hnil (X : 𝔪) (hx : (X : 𝔸) ∈ Q.nilradical) :
      ∃ z : ℂ, W.comp (operator M σ X) = z • W := by
    obtain ⟨z, hz, -⟩ := char_path hc hw X (hQ hx)
    exact ⟨z, hz⟩
  have hgen (β : Dual ℝ Q.splitPart) (hb : β ∈ Q.simpleRestrictedRoots) :
      ∃ X : 𝔪, (X : 𝔸) ∈ Q.rootSpace β ∧ ∃ z : ℂ, z ≠ 0 ∧ W.comp (operator M σ X) = z • W := by
    obtain ⟨Y, hy, n, hn, hne⟩ := hc.generic _ (lift_simple hc.minimal f hb)
    have hx : (Y : 𝔸) ∈ Q.rootSpace β := by
      exact (B.rootSpace_zeroLeviMinimalPair P hc.minimal f.splitPart_le hb.1.1.1).symm ▸ hy
    let X : 𝔪 := ⟨Y, (Q.mem_rootSpace.mp hx).1⟩
    have hX : (X : 𝔸) ∈ Q.nilradical :=
      (le_iSup₂ (f := fun α (_ : α ∈ Q.positiveRoots) => Q.rootSpace α) β hb.1) hx
    obtain ⟨z, hz, hzn⟩ := char_path hc hw X (hQ hX)
    exact ⟨X, hx, z, hzn n (by rw [P.coe_zeroLevi_exp]; exact hn) hne, hz⟩
  obtain ⟨D, hD, hd⟩ := whittakerSplitDerivatives Q σ W hnil hgen L (derived_mem h)
  refine ⟨D, continuous_span D hD, fun m => ?_⟩
  obtain ⟨k, H, n, rfl⟩ := kan (B.zeroLeviMinimalPair_isMinimal P hc.minimal f.splitPart_le) m
  let a := (M).exp ⟨H, Q.splitPart_le H.property⟩
  let u : U := ⟨_, (hc.radical _).mpr (exp_inclusion hQ n⁻¹)⟩
  have heq (τ : Dual ℂ σ.Space) (hτ : SmoothWhittaker c χ σ τ) (y : V) :
      functional (P := P) (σ := σ) τ (ρ (n : P.zeroLeviSubgroup)⁻¹ y) =
        (χ u : ℂ) * functional (P := P) (σ := σ) τ y :=
    hτ.equivariant _ u rfl _ (toSmooth M σ y).property
  refine ⟨k, fun x => ?_⟩
  let k' := (k : P.zeroLeviSubgroup)
  let n' := (n : P.zeroLeviSubgroup)
  change L (ρ (k' * a * n')⁻¹ x) = W (ρ (k' * a * n')⁻¹ (ρ k' (D (ρ k'⁻¹ x))))
  have hk (y : V) : ρ k'⁻¹ (ρ k' y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  simp only [mul_inv_rev, map_mul, Module.End.mul_apply, hk]
  unfold L W
  rw [heq η he, heq ω hw]
  exact congrArg ((χ u : ℂ) * ·) (hd H (ρ k'⁻¹ x))

end DerivedWhittaker

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
