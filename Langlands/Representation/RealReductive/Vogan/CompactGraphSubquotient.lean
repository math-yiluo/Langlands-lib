import Langlands.Representation.RealReductive.Vogan.RealParabolicCoinductionSubquotient
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Subquotients from linear relations on compact translates -/
set_option autoImplicit false
noncomputable section

namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.Automorphic
open private isGKModule_restrict from Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  (V Y : ModuleRep.{u,v,w} P) (S : Submodule ℂ (V.Space × Y.Space))

/-- The relation holds on every simultaneous compact translate. -/
def compactGraph : Submodule ℂ (V.Space × Y.Space) where
  carrier := {z | ∀ k, (V.groupAction k z.1, Y.groupAction k z.2) ∈ S}
  zero_mem' := by intro k; simp only [Prod.fst_zero, Prod.snd_zero, map_zero]; exact S.zero_mem
  add_mem' := by
    intro x y hx hy k
    simpa using S.add_mem (hx k) (hy k)
  smul_mem' := by
    intro c x hx k
    simpa using S.smul_mem c (hx k)

local notation "Γ" => compactGraph V Y S

private theorem translate_mem {x : V.Space} {y : Y.Space} (h : (x,y) ∈ Γ) (k : K) :
    (V.groupAction k x, Y.groupAction k y) ∈ Γ := by
  intro l
  simpa only [map_mul, Module.End.mul_apply] using h (l*k)

private theorem tangent_mem {x : V.Space} {y : Y.Space} (h : (x,y) ∈ Γ)
    (γ : ℝ → K) (a : L) (ha : P.IsTangent γ a) :
    (V.lieAction a x, Y.lieAction a y) ∈ S := by
  rw [← Submodule.Quotient.mk_eq_zero S, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  let g := f.comp S.mkQ
  let l := g.comp (LinearMap.inl ℂ V.Space Y.Space)
  let r := g.comp (LinearMap.inr ℂ V.Space Y.Space)
  have he (v : V.Space) (w : Y.Space) : l v + r w = f (Submodule.Quotient.mk (p := S) (v,w)) := by
    change g (v,0) + g (0,w) = g (v,w)
    rw [← map_add]; simp
  have hd := (V.isGKModule.2.2.1 γ a ha x l).add (Y.isGKModule.2.2.1 γ a ha y r)
  rw [← he]
  refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
  apply Filter.Eventually.of_forall
  intro t
  change l _ + r _ = 0
  rw [he, (Submodule.Quotient.mk_eq_zero S).mpr (h (γ t)), map_zero]

/-- It suffices to check a local relation in directions spanning the Lie
algebra together with the tangents of the compact group. -/
def CompactGraphSubquotientStatement (p : Set L) : Prop :=
  (∀ U : Submodule ℂ L, p ⊆ U → (∀ γ a, P.IsTangent γ a → a ∈ U) → ∀ a, a ∈ U) →
  (∀ a ∈ p, ∀ x y, (x,y) ∈ S → (V.lieAction a x, Y.lieAction a y) ∈ S) →
  (∀ y, ((0 : V.Space),y) ∈ Γ → y = 0) →
  (∀ y, ∃ x, (x,y) ∈ Γ) → Y.OccursAsSubquotient V

theorem compactGraphSubquotient (p : Set L) : V.CompactGraphSubquotientStatement Y S p := by
  intro hspan hlocal hzero hlift
  have hlie (x : V.Space) (y : Y.Space) (h : (x,y) ∈ Γ) (a : L) :
      (V.lieAction a x, Y.lieAction a y) ∈ Γ := by
    intro k
    change (V.groupAction k (V.lieAction a x), Y.groupAction k (Y.lieAction a y)) ∈ S
    rw [V.isGKModule.2.2.2, Y.isGKModule.2.2.2]
    let A : L →ₗ[ℂ] V.Space := (LinearMap.applyₗ (R := ℂ) (V.groupAction k x)).comp V.lieAction.toLinearMap
    let B : L →ₗ[ℂ] Y.Space := (LinearMap.applyₗ (R := ℂ) (Y.groupAction k y)).comp Y.lieAction.toLinearMap
    exact hspan (S.comap (A.prod B)) (fun b hb => hlocal b hb _ _ (h k))
      (fun γ b hb => tangent_mem V Y S (translate_mem V Y S h k) γ b hb) (P.ad k a)
  let U := (Γ).map (LinearMap.fst ℂ V.Space Y.Space)
  have mem (x : V.Space) : x ∈ U ↔ ∃ y, (x,y) ∈ Γ := by
    constructor
    · rintro ⟨⟨a,y⟩, h, rfl⟩; exact ⟨y,h⟩
    · rintro ⟨y,h⟩; exact ⟨(x,y), h, rfl⟩
  have hU : PlaceComponent.IsStable V.groupAction V.lieAction U := by
    constructor
    · intro k x hx
      obtain ⟨y,hy⟩ := (mem x).mp hx
      exact (mem _).mpr ⟨_, translate_mem V Y S hy k⟩
    · intro a x hx
      obtain ⟨y,hy⟩ := (mem x).mp hx
      exact (mem _).mpr ⟨_, hlie x y hy a⟩
  let W : ModuleRep.{u,v,w} P :=
    { Space := U
      groupAction := PlaceComponent.restrictCompact hU
      lieAction := PlaceComponent.restrictLie hU
      isGKModule := isGKModule_restrict P hU V.isGKModule }
  have unique {x : V.Space} {y z : Y.Space} (hy : (x,y) ∈ Γ) (hz : (x,z) ∈ Γ) : y = z := by
    apply sub_eq_zero.mp
    apply hzero
    simpa using (Γ).sub_mem hy hz
  choose q hq using fun x : U => (mem x.val).mp x.prop
  let Q : U →ₗ[ℂ] Y.Space :=
    { toFun := q
      map_add' := fun x z => unique (hq (x+z)) ((Γ).add_mem (hq x) (hq z))
      map_smul' := fun c x => unique (hq (c • x)) ((Γ).smul_mem c (hq x)) }
  refine ⟨W, U.subtype, Q, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, U.subtype_injective, ⟨?_, ?_⟩, ?_⟩
  · intro k x
    exact unique (hq (W.groupAction k x)) (translate_mem V Y S (hq x) k)
  · intro a x
    exact unique (hq (W.lieAction a x)) (hlie _ _ (hq x) a)
  · intro y
    obtain ⟨x,hx⟩ := hlift y
    exact ⟨⟨x, (mem x).mpr ⟨y,hx⟩⟩, unique (hq _) hx⟩

#check CompactGraphSubquotientStatement
end Langlands.Archimedean.HarishChandraPair.ModuleRep
