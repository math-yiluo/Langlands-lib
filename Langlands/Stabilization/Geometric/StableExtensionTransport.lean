import Langlands.Stabilization.Geometric.StableFlagSupport

/-! # Stable transport by conjugations of extension marks -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w

namespace Langlands.Stabilization.Geometric
namespace UnramifiedLeviSystem.Matching

variable {U : UnramifiedLeviSystem.{u,v,w}}

def reverse (P : U.Matching) : U.Matching where
  rel a b := P.rel b a
  active a b h := (P.active b a h).symm
  step a b h ha hb := by
    obtain ⟨ht,σ,hσ⟩ := P.step b a h hb ha
    refine ⟨ht.symm,σ.symm,fun e => ?_⟩
    have he := hσ (σ.symm e)
    rw [Equiv.apply_symm_apply] at he
    exact ⟨he.1.symm,he.2⟩

def compose (P Q : U.Matching) : U.Matching where
  rel a c := ∃ b, P.rel a b ∧ Q.rel b c
  active a c h := by
    obtain ⟨b,hb,hc⟩ := h
    exact (P.active a b hb).trans (Q.active b c hc)
  step a c h ha hc := by
    obtain ⟨b,h₁,h₂⟩ := h
    have hb := (P.active a b h₁).mp ha
    obtain ⟨ht,σ,hσ⟩ := P.step a b h₁ ha hb
    obtain ⟨hs,τ,hτ⟩ := Q.step b c h₂ hb hc
    exact ⟨ht.trans hs,σ.trans τ,fun e => ⟨(hσ e).1.trans (hτ (σ e)).1,
      _,(hσ e).2,(hτ (σ e)).2⟩⟩

/-- Each pair of entries can use its own comparison of ordinary values and branches. -/
def largest (U : UnramifiedLeviSystem.{u,v,w}) : U.Matching where
  rel a b := ∃ P : U.Matching, P.rel a b
  active a b h := by
    obtain ⟨P,h⟩ := h
    exact P.active a b h
  step a b h ha hb := by
    obtain ⟨P,h⟩ := h
    obtain ⟨ht,σ,hσ⟩ := P.step a b h ha hb
    exact ⟨ht,σ,fun e => ⟨(hσ e).1,P,(hσ e).2⟩⟩

theorem equivalence (U : UnramifiedLeviSystem.{u,v,w}) : Equivalence (largest U).rel where
  refl _ := ⟨refl U,rfl⟩
  symm := by
    rintro a b ⟨P,h⟩
    exact ⟨P.reverse,h⟩
  trans := by
    rintro a b c ⟨P,h⟩ ⟨Q,k⟩
    exact ⟨P.compose Q,b,h,k⟩

theorem transport {G I : Type*} [Group G] [MulAction G I] (f : I → U.StableEntry)
    {s : Set G} (hs : Subgroup.closure s = ⊤)
    (h : ∀ x ∈ s, ∀ i, (largest U).rel (f i) (f (x • i)))
    (x : G) (i : I) : (largest U).rel (f i) (f (x • i)) := by
  have hx : x ∈ Subgroup.closure s := by rw [hs]; exact Subgroup.mem_top _
  induction hx using Subgroup.closure_induction generalizing i with
  | mem y hy => exact h y hy i
  | one => rw [one_smul]; exact (equivalence U).refl _
  | mul x y _ _ ihx ihy =>
    rw [mul_smul]
    exact (equivalence U).trans (ihy i) (ihx (y • i))
  | inv y _ ih =>
    have h' := ih (y⁻¹ • i)
    rw [smul_inv_smul] at h'
    exact (equivalence U).symm h'

end UnramifiedLeviSystem.Matching

open Coefficient UnramifiedLeviSystem

namespace ArithmeticRow.Inclusion.Actions

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {q : FinitePlace F}
    {U : UnramifiedLeviSystem.{0,0,0}} {a : U.Pair} {m : U.Datum a}
    {J : ArithmeticRow A B q U a m} {ι : J.Inclusion} {I : Type}
    {P : I → LeviPairOrbit.{0}} (Y : ι.Actions P) (L : ι.Enumeration (U.Ext a m))
    (l : J.model.Y.endoClasses J.places)

/-- The chosen matrix conjugations need only generate the finite images. -/
def GeneratorTests : Prop :=
  ∃ s : Set ι.stabilizer, (∀ g, Subgroup.closure (Y.project g '' s) = ⊤) ∧
    ∀ x ∈ s, ∀ e e', (L.lookup e).val.move x.val = (L.lookup e').val →
      (Matching.largest U).rel (J.targetEntry e l) (J.targetEntry e' l)

theorem match_move (h : Y.GeneratorTests L l) (g : I) (x : (P g).extensions.group)
    (i : (P g).extensions.space) :
    (Matching.largest U).rel (J.targetEntry (Y.identify L g i) l)
      (J.targetEntry (Y.identify L g (x • i)) l) := by
  obtain ⟨s,hs,ht⟩ := h
  refine Matching.transport (fun j => J.targetEntry (Y.identify L g j) l) (hs g) ?_ x i
  rintro _ ⟨y,hy,rfl⟩ j
  apply ht y hy
  simp only [identify, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact Y.transport g y j

theorem match_class (h : Y.GeneratorTests L l) (e e' : U.Ext a m)
    (he : Y.classify L e = Y.classify L e') :
    (Matching.largest U).rel (J.targetEntry e l) (J.targetEntry e' l) := by
  let g := Y.classify L e'
  have aux : ∀ t, Y.classify L t = g →
      (Matching.largest U).rel (J.targetEntry (Y.identify L g (P g).extensions.point) l)
        (J.targetEntry t l) := by
    intro t ht
    obtain ⟨i,rfl⟩ := (Y.identify L g).surjective t
    obtain ⟨x,rfl⟩ := (Y.orbit L g i).mpr ht
    exact Y.match_move L l h g x _
  exact (Matching.equivalence U).trans ((Matching.equivalence U).symm (aux e he)) (aux e' rfl)

end ArithmeticRow.Inclusion.Actions
end Langlands.Stabilization.Geometric
