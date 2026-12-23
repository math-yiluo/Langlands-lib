import Langlands.Stabilization.Ordinary.Spectral.DiscreteUniqueness
import Langlands.Stabilization.Ordinary.Spectral.DiscreteCoefficients

/-! # Character coordinates on ordinary discrete support -/

noncomputable section

set_option maxHeartbeats 400000

open scoped Classical
open Filter Langlands.Global Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

open AdelicDiscrete DiscreteCoverage

universe w u v
variable {F : Type} [Field F] [NumberField F]

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

namespace Site

variable (X : Site.{w} F) {t : ℝ}

/-- Forgetting nonvanishing of the coefficient retains a tagged class
with the same central character and radius. -/
def onFibre (t : ℝ) : X.data.Support t ↪ X.data.Fibre t where
  toFun π := ⟨π.1, π.2.val, π.2.property.1.1, π.2.property.2⟩
  inj' := by
    rintro ⟨i, π⟩ ⟨j, σ⟩ h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
    have hv := congrArg Subtype.val (eq_of_heq h')
    exact congrArg (Sigma.mk i) (Subtype.ext hv)

theorem support_traceable (π : X.data.Support t) (x : X.Test) :
    π.2.val.Traceable (X.data.component π.1).dg (sectionMap X.data π.1 (x π.1)).val := by
  obtain ⟨_, M, _, hM, f, rfl⟩ := (eventually_range X.level x).exists
  exact (X.data.component π.1).traceable t _ (X.estimated t M hM f π.1) π.2

/-- Actual irreducible character on the central projection. -/
def supportForm (π : X.data.Support t) : X.Test →ₗ[ℂ] ℂ where
  toFun := character X.data (X.data.tag π)
  map_add' x y := by
    obtain ⟨M, hM, ⟨f, rfl⟩, g, rfl⟩ := pair X.level x y
    rw [← map_add]
    exact M.value_add π (X.estimated t M hM f) (X.estimated t M hM g)
  map_smul' c x := by
    obtain ⟨_, M, _, hM, f, rfl⟩ := (eventually_range X.level x).exists
    rw [← map_smul]
    exact M.value_smul π c (X.estimated t M hM f)

theorem supportForm_extend (π : X.data.Support t) (M : X.data.Level) (f : M.Tests) :
    X.supportForm π (extend M f) = M.value (X.data.tag π) f :=
  character_extend M (X.data.tag π) f

private theorem extend_sum {α β : Type*} (j : α ↪ β) (c : α → ℂ)
    (g : β → ℂ) (h : HasSum (fun a => c a * g (j a)) 0) :
    HasSum (fun b => Function.extend j c (0 : β → ℂ) b * g b) 0 := by
  refine (j.injective.hasSum_iff (f := fun b => Function.extend j c (0 : β → ℂ) b * g b)
    (fun b hn => by rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply, zero_mul])).mp ?_
  simpa only [Function.comp_def, j.injective.extend_apply] using h

variable {α : Type*} (e : α ↪ X.data.Support t)
  (hd : NormOneDetectionStatement.{0}) (hs : NormOneSquareStatement)

include hd hs in
theorem independent :
    IndependentOn (fun a x => X.supportForm (e a) x) Set.univ := by
  intro c hsum hz
  let j := e.trans (X.onFibre t)
  let b := Function.extend j c (0 : X.data.Fibre t → ℂ)
  have bj (a : α) : b (j a) = c a := j.injective.extend_apply _ _ _
  have bout (π : X.data.Fibre t) (hn : π ∉ Set.range j) : b π = 0 :=
    Function.extend_apply' _ _ _ hn
  have ht : TraceableOn X.level b := by
    intro M hM f π hπ
    have hmem : π ∈ Set.range j := Classical.byContradiction fun hn => hπ (bout π hn)
    obtain ⟨a, rfl⟩ := hmem
    exact (X.data.component (e a).1).traceable t _ (X.estimated t M hM f (e a).1) (e a).2
  have hb : b = 0 := by
    apply eq_zero_of_hasSum X.level hd hs b ht
    intro M _ f
    refine extend_sum j c (fun π => M.value ⟨π.1, π.2.val⟩ f) ?_
    have h : HasSum (fun a => c a * X.supportForm (e a) (extend M f)) 0 :=
      (hsum (extend M f) (Set.mem_univ _)).hasSum_iff.mpr (hz (extend M f) (Set.mem_univ _))
    have hv (a : α) : (⟨(j a).1, (j a).2.val⟩ : DiscreteClass X.S.G) = X.data.tag (e a) := rfl
    refine h.congr_fun fun a => ?_
    rw [hv, X.supportForm_extend]
  exact funext fun a => (bj a).symm.trans (congrFun hb (j a))

/-- Finiteness is required per test, only within the chosen subfamily. -/
def LocallyFinite : Prop :=
  ∀ x : X.Test, (Function.support fun a => X.supportForm (e a) x).Finite

def coordinates (hd : NormOneDetectionStatement.{0}) (hs : NormOneSquareStatement)
    (hf : X.LocallyFinite e) : CharacterCoordinates X.Test α where
  eval := {
    toFun := fun x => Finsupp.ofSupportFinite _ (hf x)
    map_add' := by
      intro x y
      exact Finsupp.ext fun a => map_add (X.supportForm (e a)) x y
    map_smul' := by
      intro c x
      exact Finsupp.ext fun a => map_smul (X.supportForm (e a)) c x }
  independent := X.independent e hd hs

include hd hs in
theorem eventually_isolate [Finite α] (a : α) :
    ∀ᶠ V : Finset (Place F) in atTop, ∃ M : X.data.Level, M.V = V ∧ Refines X.level M ∧
      ∃ f : M.Tests, ∀ b, M.value (X.data.tag (e b)) f = if b = a then 1 else 0 := by
  let E := X.coordinates e hd hs (fun _ => Set.toFinite _)
  filter_upwards [eventually_range X.level (E.test a)] with V hV
  obtain ⟨M, hM, rM, f, hf⟩ := hV
  refine ⟨M, hM, rM, f, fun b => ?_⟩
  change E.eval (extend M f) b = _
  rw [hf, E.eval_test, Finsupp.single_apply]
  rw [show a = b ↔ b = a from eq_comm]

end Site

namespace Diagram.Parameters

variable {ι : Type u} {A : Diagram.{w,u} F ι} (P : Parameters.{w,u,v} A)
  (i : ι) (t : ℝ) (ν : P.Ω i)

def atLabelEmbedding : P.AtLabel i t ν ↪ (A.site i).data.Support t :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The extension consisting solely of ordinary support. No claim of
exhaustion of the endoscopic spectrum is made. -/
def ordinaryCoordinates (hd : NormOneDetectionStatement.{0}) (hs : NormOneSquareStatement)
    (hf : (A.site i).LocallyFinite (P.atLabelEmbedding i t ν)) :
    P.Extension i t ν where
  Index := P.AtLabel i t ν
  chars := (A.site i).coordinates (P.atLabelEmbedding i t ν) hd hs hf
  loc := Function.Embedding.refl _
  agrees _ _ := rfl

end Diagram.Parameters

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
