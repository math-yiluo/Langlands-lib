import Langlands.Stabilization.Geometric.LocalCompactModification
import Langlands.Stabilization.Geometric.LocalHeightSlice
import Langlands.Stabilization.Local.StableSupportProof
import Langlands.Stabilization.Local.EndoscopicIntegralProof
import Langlands.Stabilization.Local.EndoscopicQuotient

/-! # Support on class parameters for the supplementary distributions -/

noncomputable section

open Set MeasureTheory Topology Langlands.Global Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.Ordinary
open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open scoped Classical Pointwise

set_option autoImplicit false

universe u v w z s a b t r k l q

namespace Langlands.Stabilization.Geometric

/-- Regular values supported over a compact subset of the class parameter space.
No continuity of a function on the set of regular indices is needed. -/
def boundedClassValues {Γ : Type z} {Y : Type s} [TopologicalSpace Y]
    (p : Γ → Y) : Submodule ℂ (Γ → ℂ) where
  carrier := {v | ∃ K : Set Y, IsCompact K ∧ ∀ i, v i ≠ 0 → p i ∈ K}
  zero_mem' := ⟨∅, isCompact_empty, fun _ h => False.elim (h rfl)⟩
  add_mem' := by
    rintro v v' ⟨K, hK, hk⟩ ⟨L, hL, hl⟩
    refine ⟨K ∪ L, hK.union hL, fun i hn => ?_⟩
    by_cases h : v i = 0
    · exact Or.inr (hl i (by simpa only [Pi.add_apply, h, zero_add] using hn))
    · exact Or.inl (hk i h)
  smul_mem' := by
    rintro c v ⟨K, hK, hk⟩
    exact ⟨K, hK, fun i hn => hk i fun hi => hn (by rw [Pi.smul_apply, hi, smul_zero])⟩

/-- A compact bound on the class parameters giving nonzero values for each fixed test.
The parameter can already incorporate translation by the centre. -/
def ClassSupport {Γ : Type z} {Y : Type s} [TopologicalSpace Y] {E : Type t}
    (p : Γ → Y) (F : Γ → E → ℂ) : Prop :=
  ∀ f, ∃ K : Set Y, IsCompact K ∧ ∀ i, F i f ≠ 0 → p i ∈ K

namespace ClassSupport

variable {Γ : Type z} {Y : Type s} [TopologicalSpace Y] {p : Γ → Y}
  {E : Type t} {F : Γ → E → ℂ}

/-- From support before passage to the class parameter. -/
theorem of_supported {X : Type a} [TopologicalSpace X] (H : Type b) [Group H] [MulAction H X]
    (π : X → Y) (hp : Continuous π) (hi : ∀ (h : H) x, π (h • x) = π x)
    (supp : Γ → Set X) (hs : ∀ i, ∀ x ∈ supp i, π x = p i)
    (hb : SupportedOnCompact H supp F) : ClassSupport p F := by
  intro f
  obtain ⟨K, hK, hk⟩ := hb f
  refine ⟨π '' K, hK.image hp, fun i hn => ?_⟩
  obtain ⟨x, hx, h, y, hy, rfl⟩ := Set.not_disjoint_iff.mp (mt (hk i) hn)
  exact ⟨y, hy, (hi h y).symm.trans (hs i _ hx)⟩

/-- Pull the ambient compact bound back to Levi parameters by a proper class map.
The elements `a i` are the ambient images of the Levi arguments. The weights and
normalizing factors may vary with the argument. -/
theorem of_weighted_orbits {G : Type u} [Group G] [TopologicalSpace G]
    (Z : Subgroup G) {T : Type v} [TopologicalSpace T] (π : G → T) (hp : Continuous π)
    (hi : ∀ (z : Z) (g x : G), π (z.val * (g * x * g⁻¹)) = π x)
    (j : Y → T) (hj : IsProperMap j) (a : Γ → G) (ha : ∀ i, π (a i) = j (p i))
    (z : Γ → Z) (μ : ∀ i, OrbitalLift.QuotientMeasure (a i))
    (w : ∀ i, LeftQuotient (twistedCentralizer (MonoidHom.id G) (a i)) → ℂ) (c : Γ → ℂ)
    (test : E → G → ℂ) (ht : ∀ f, HasCompactSupportModulo Z (test f))
    (he : ∀ i f, F i f = c i * ∫ q, w i q * twistedOrbitFunction (MonoidHom.id G) (a i)
      (fun x => test f ((z i).val * x)) q ∂(μ i).ν) : ClassSupport p F := by
  intro f
  obtain ⟨K, hK, hk⟩ := bounded_weighted_orbitValues Z π hp hi (test f) (ht f)
  refine ⟨j ⁻¹' K, hj.isCompact_preimage hK, fun i hn => ?_⟩
  rw [mem_preimage, ← ha]
  exact hk (a i) (z i) (μ i) (w i) (fun h => hn (by rw [he, h, mul_zero]))

/-- Transport by a continuous change of parameter and pullback of tests. -/
theorem map {T : Type a} [TopologicalSpace T] {B : Type b} {p' : Γ → T}
    (h : ClassSupport p F) (j : Y → T) (hj : Continuous j) (he : ∀ i, j (p i) = p' i)
    (f : B → E) : ClassSupport p' (fun i x => F i (f x)) := by
  intro x
  obtain ⟨K, hK, hk⟩ := h (f x)
  exact ⟨j '' K, hK.image hj, fun i hi => ⟨_, hk i hi, he i⟩⟩

section Recursion

/-- On a class space the saturating group can be taken trivial. -/
private abbrev fixedAction (Y : Type s) : MulAction Unit Y where
  smul _ y := y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] fixedAction

private theorem singleton_iff : SupportedOnCompact Unit (fun i => {p i}) F ↔ ClassSupport p F := by
  refine ⟨of_supported Unit id continuous_id (fun _ _ => rfl) _ (fun i _ h => h), ?_⟩
  intro h f
  obtain ⟨K, hK, hk⟩ := h f
  refine ⟨K, hK, fun i hi => ?_⟩
  by_contra hn
  exact Set.disjoint_left.mp hi (mem_singleton _) ⟨1, p i, hk i hn, rfl⟩

variable {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]

/-- Support of the compact weighted rows from the support of the original weighted
orbital integrals and the defining triangular recursion. -/
theorem recursion [PartialOrder ι] [Fintype ι] (C : CompactSystem A)
    (J : Γ → ∀ G, (A G).Test →ₗ[ℂ] ℂ) (cI : Γ → CompactSystem.Row A ℂ)
    (hr : ∀ i, C.Recursion (J i) (cI i))
    (hb : ∀ G, ClassSupport p fun i f => J i G f) :
    ∀ G, ClassSupport p fun i f => cI i G f :=
  fun G => singleton_iff.mp (CompactSystem.support C Unit (fun i => {p i}) J cI hr
    (fun L => singleton_iff.mpr (hb L)) G)

/-- Both the recursive stable subtraction on ordinary tests and its stable lift. -/
theorem stable (S : StableSystem.{u,v,w,r,k} A B W) (cI : Γ → CompactSystem.Row A ℂ)
    (hb : ∀ G, ClassSupport p fun i f => cI i G f) (G : ι) :
    ClassSupport p (fun i f => S.stableIntegral (cI i) G f) ∧
    ClassSupport p (fun i f => S.stable (cI i) G f) := by
  have h := StableSystem.stableSupport S Unit (fun i => {p i}) cI
    (fun L => singleton_iff.mpr (hb L)) G
  exact ⟨singleton_iff.mp h.1, singleton_iff.mp h.2⟩

/-- The compact form for an individual Levi datum including its ambient transfers. -/
theorem endoscopic {C D : Tests.{u,v}} (S : StableSystem.{u,v,w,r,k} A B W)
    (cI : ∀ G, Dist D →ₗ[ℂ] Dist (A G)) (δ : Γ → Dist D)
    (hb : ∀ G, ClassSupport p fun i f => cI G (δ i) f)
    (R : EndoscopicFamily.{u,v,w,k,l} C B W) :
    ClassSupport p (fun i f => R.compactIntegral S cI (δ i) f) := by
  have h := EndoscopicFamily.compactIntegralSupport (C := C) StableSystem.stableSupport
    S cI Unit (fun i => {p i}) δ (fun L => singleton_iff.mpr (hb L))
  exact singleton_iff.mp (h.1 R)

end Recursion

/-- Sum the individual compact forms on a presentation by transfers. Each argument
of the presentation has its own class parameter, mapped continuously to the original
class whenever the argument is nonzero. -/
theorem transfers {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
    {ι : Type k} [Fintype ι] (R : ι → WeightedTransfer A W)
    (U : ∀ j, Submodule ℂ (Dist (R j).target))
    (I : ∀ j, Dist (R j).target →ₗ[ℂ] Dist B)
    (G : Dist A →ₗ[ℂ] Dist B) (hg : Computes R U I G)
    (γ : Γ → Dist A) (d : Γ → ∀ j, U j) (hd : ∀ i, leviTransferSum R U (d i) = γ i)
    {T : ι → Type a} [∀ j, TopologicalSpace (T j)] (q : ∀ j, Γ → T j)
    (π : ∀ j, T j → Y) (hc : ∀ j, Continuous (π j))
    (hm : ∀ i j, d i j ≠ 0 → π j (q j i) = p i)
    (hb : ∀ j, ClassSupport (q j) fun i f => I j (d i j) f) :
    ClassSupport p (fun i f => G (γ i) f) := by
  intro f
  have hs : (fun i => G (γ i) f) = ∑ j, fun i => I j (d i j) f := by
    funext i
    rw [← hd, hg, Finset.sum_apply]
  change (fun i => G (γ i) f) ∈ boundedClassValues p
  rw [hs]
  apply Submodule.sum_mem
  intro j _
  obtain ⟨K, hK, hk⟩ := hb j f
  refine ⟨π j '' K, hK.image (hc j), fun i hi => ⟨_, hk i hi, hm i j ?_⟩⟩
  intro hz
  apply hi
  change I j (d i j) f = 0
  simp only [hz, Submodule.coe_zero, map_zero, LinearMap.zero_apply]

theorem sub {F' : Γ → E → ℂ} (h : ClassSupport p F) (h' : ClassSupport p F') :
    ClassSupport p (fun i f => F i f - F' i f) :=
  fun f => (boundedClassValues p).sub_mem (show (fun i => F i f) ∈ boundedClassValues p from h f)
    (show (fun i => F' i f) ∈ boundedClassValues p from h' f)

end ClassSupport

variable {X : Type a} {H : Type t} [AddCommGroup H] [Module ℂ H]
  {Q : Type b} [AddCommGroup Q] [Module ℂ Q] {ev : X → Q →ₗ[ℂ] ℂ}
  {S : Set X} {Y : Type s} [TopologicalSpace Y] {p : S → Y}

/-- The compact bound needed by `centralEpsilon_ordinaryCompactModification` from
the two supplementary forms, with potentially different compact sets. -/
theorem OrdinaryCompactModification.bounded
    (m : OrdinaryCompactModification.{t,l,k,a,b} X H Q ev)
    (h : ClassSupport p fun i f => m.Ihat f i.val)
    (he : ClassSupport p fun i f => m.IhatE f i.val) :
    ∀ f, ∃ K : Set Y, IsCompact K ∧ ∀ j : S, m.supplementary f j.val ≠ 0 → p j ∈ K :=
  he.sub h

/-- Support of the supplementary stable form when it is the recursive subtraction
evaluated on the ordinary test image. -/
theorem StableCompactModification.bounded
    (m : StableCompactModification.{t,l,k,a,b,q} X H Q ev)
    {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type r} [Group W] [TopologicalSpace W]
    (R : StableSystem.{u,v,w,z,r} A B W) (cI : S → CompactSystem.Row A ℂ)
    (hb : ∀ G, ClassSupport p fun i f => cI i G f) (G : ι) (test : H → (A G).Q)
    (he : ∀ f i, m.Shat f i.val = R.stableIntegral (cI i) G (test f)) :
    ∀ f, ∃ K : Set Y, IsCompact K ∧ ∀ j : S, m.Shat f j.val ≠ 0 → p j ∈ K := by
  intro f
  obtain ⟨K, hK, hk⟩ := (ClassSupport.stable R cI hb G).1 (test f)
  exact ⟨K, hK, fun i hi => hk i fun h => hi ((he f i).trans h)⟩

#check ClassSupport

end Langlands.Stabilization.Geometric
