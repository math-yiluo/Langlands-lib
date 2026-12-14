import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedProjection
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactRange

/-! # Evaluation and lifting for the compact picture of real block induction -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear LeviTensor
open private compactRestrictionAction compactRestriction_action from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactRange

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
local notation "R" => glReal N
local notation "V" => realInducedPairModule π s

/-- The compact group of the function model in the real pair. -/
def realCompactMap (N : ℕ) : unitaryCompact ℝ N →* (glReal N).maximalCompact :=
  (unitaryCompact ℝ N).subtype.codRestrict _ fun k => (glReal_mem_maximalCompact_iff N k).mpr k.prop

theorem realCompactMap_surjective : Function.Surjective (realCompactMap N) :=
  fun k => ⟨⟨k.val, (glReal_mem_maximalCompact_iff N k).mp k.prop⟩, rfl⟩

/-- The compact Levi acting through the real pair. -/
def realCompactLeviMap (B : BlockShape N) : leviCompact ℝ B →* (glReal N).maximalCompact :=
  (realCompactMap N).comp (compactLeviInclusion B)

/-- The normalized Levi slice at the identity. -/
def realInducedEvaluation : (V).Space →ₗ[ℂ] kFiniteLeviProduct π :=
  (LinearMap.proj 1).comp (((compactLeviProductRep π).coindV (compactLeviInclusion B)).subtype.comp
    (compactRestrictionToCoindV π s))

local notation "c" => realInducedEvaluation π s

theorem realInducedEvaluation_translate (k : unitaryCompact ℝ N) (f : inducedKFinite π s) :
    c ((V).groupAction (realCompactMap N k) f) = (compactRestrictionToCoindV π s f).val k := by
  change (compactRestrictionToCoindV π s (compactRestrictionAction π s k f)).val 1 = _
  rw [compactRestriction_action]
  change (compactRestrictionToCoindV π s f).val (1*k) = _
  rw [one_mul]

theorem realInducedEvaluation_separates (x : (V).Space)
    (hx : ∀ k, c ((V).groupAction k x) = 0) : x = 0 := by
  apply compactRestriction_injective s
  rw [map_zero]
  funext k
  have h := hx (realCompactMap N k)
  rw [realInducedEvaluation_translate] at h
  exact congrArg Subtype.val h

theorem realInducedEvaluation_levi (q : leviCompact ℝ B) (x : (V).Space) :
    c ((V).groupAction (realCompactLeviMap B q) x) = compactLeviProductRep π q (c x) := by
  change c ((V).groupAction (realCompactMap N (compactLeviInclusion B q)) x) = _
  rw [realInducedEvaluation_translate]
  simpa only [mul_one] using! (compactRestrictionToCoindV π s x).property q 1

variable (X : ModuleRep.{0,0,0} (glReal N).harishChandraPair)
  (t : X.Space →ₗ[ℂ] kFiniteLeviProduct π)

/-- Every compact Levi map on a pair module lifts to a compact intertwiner
into the induced functions with prescribed evaluation. -/
def RealCompactEvaluationStatement : Prop :=
  (∀ q x, t (X.groupAction (realCompactLeviMap B q) x) = compactLeviProductRep π q (t x)) →
  ∃ g : X.Space →ₗ[ℂ] (V).Space,
    (∀ k x, g (X.groupAction k x) = (V).groupAction k (g x)) ∧ (c).comp g = t

set_option maxHeartbeats 1600000 in
theorem realCompactEvaluation : RealCompactEvaluationStatement π s X t := by
  intro ht
  let A : X.Space →ₗ[ℂ] CompactChart ℝ B := LinearMap.pi fun k =>
    (kFiniteLeviProduct π).subtype.comp (t.comp (X.groupAction (realCompactMap N k)))
  have he (x : X.Space) : ∃ f : inducedKFinite π s, compactRestriction f = A x := by
    apply compactSliceExtension.1 N B π s
    · constructor
      · intro k
        rw [leviProduct_eq_leviSpan]
        exact leviSpan_mono (fun _ => inf_le_left)
          ((kFiniteLeviProduct_eq_leviSpan π).le (t (X.groupAction (realCompactMap N k) x)).property)
      · intro q k m
        change (t (X.groupAction (realCompactMap N (compactLeviInclusion B q * k)) x)).val m = _
        rw [map_mul, map_mul, Module.End.mul_apply]
        exact congrArg (fun z : kFiniteLeviProduct π => z.val m)
          (ht q (X.groupAction (realCompactMap N k) x))
    · intro m
      have hc : Continuous (realCompactMap N) := continuous_subtype_val.subtype_mk _
      exact (X.isGKModule.2.1 x ((LinearMap.proj m).comp ((kFiniteLeviProduct π).subtype.comp t))).comp hc
    · have : FiniteDimensional ℂ (FiniteVectors.orbitSpan X.groupAction x) := X.isGKModule.1 x
      apply Submodule.finiteDimensional_of_le (S₂ := (FiniteVectors.orbitSpan X.groupAction x).map A)
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      refine ⟨_, FiniteVectors.action_mem_orbitSpan _ (realCompactMap N k) x, ?_⟩
      funext a
      change (t (X.groupAction (realCompactMap N a) (X.groupAction (realCompactMap N k) x))).val =
        (t (X.groupAction (realCompactMap N (a*k)) x)).val
      rw [map_mul, map_mul, Module.End.mul_apply]
  choose f hf using he
  let g : X.Space →ₗ[ℂ] (V).Space :=
    { toFun := f
      map_add' := fun x y => compactRestriction_injective s (by rw [hf, map_add, map_add, hf, hf])
      map_smul' := fun a x => compactRestriction_injective s (by rw [hf, map_smul, map_smul, hf]; rfl) }
  have h (x : X.Space) (k : (R).maximalCompact) :
      c ((V).groupAction k (g x)) = t (X.groupAction k x) := by
    obtain ⟨l,rfl⟩ := realCompactMap_surjective k
    rw [realInducedEvaluation_translate]
    exact Subtype.ext (congrFun (hf x) l)
  refine ⟨g, ?_, LinearMap.ext fun x => ?_⟩
  · intro k x
    apply sub_eq_zero.mp
    apply realInducedEvaluation_separates
    intro l
    have heq := h x (l*k)
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at heq
    rw [map_sub, map_sub, h, heq, sub_self]
  · simpa only [map_one, Module.End.one_apply] using! h x 1

#check RealCompactEvaluationStatement
end Langlands.NormalizedIntertwining.Archimedean
