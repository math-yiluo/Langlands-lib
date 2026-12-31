import Langlands.Stabilization.Global.SimpleTrace
import Langlands.Endoscopy.Archimedean.FiniteTypeTransferProof
import Langlands.Endoscopy.Archimedean.PaleyWienerTranslationProof

/-! # Construction of the joint spectral model -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy.Archimedean
open PW PW.Levi PW.Levi.Characters CompactTransfer

namespace Langlands.Stabilization.Global
namespace SimpleSpectrum

variable {A : Tests.{0,0}} {U : Type} {M : TraceModel.{0,0,0,0,0,0,0,0,0,0,0} A U}
  {B : Target.{0,0}} {H V : Type} [Group H] [MulAction H V]
  {N : StableModel.{0,0,0,0,0,0,0,0,0,0,0,0,0} B H V}
  {J : Type} {Q : Data J}

private theorem unpack {r : Radius} {f : (combined M).Family} (hf : (combined M).Full r f) :
    ∃ g, flatten M g = f := by
  have h (a : M.Levi) : (data M.C a).Full r (fun i => f ⟨a,i⟩) := by
    refine ⟨fun i => hf.1 ⟨a,i⟩, fun n => ?_⟩
    obtain ⟨c,hc,h⟩ := hf.2 n
    exact ⟨c,hc,fun i => h ⟨a,i⟩⟩
  exact ⟨fun a => (data M.C a).incl r ⟨_, h a⟩, rfl⟩

private theorem sourceImage {R : Setoid (combined M).Point}
    (hw : WeylRows M R) {f : (combined M).Family} (hi : Invariant _ R f)
    (hp : ∃ r : Radius, (combined M).Full r f) (hs : ∃ s, Supported _ s f) :
    ∃ g : A.test, (∃ Ω, A.bounded Ω g) ∧ flatten M (M.Φ g) = f := by
  classical
  obtain ⟨r, hr⟩ := hp
  obtain ⟨g, rfl⟩ := unpack hr
  have hm : g ∈ LinearMap.range M.Φ := by
    rw [M.image]
    intro σ
    apply values_injective (data M.C)
    funext y
    let p : (combined M).Point := ⟨⟨y.1,y.2.1⟩,y.2.2⟩
    obtain ⟨q,hq,h⟩ := hw σ p
    exact (h g).trans (hi p q hq).symm
  obtain ⟨t, rfl⟩ := hm
  obtain ⟨s, hs⟩ := hs
  let μ : Index M → U := fun i => types M.C i.1 i.2
  have supp : M.coords.Supported (s.image μ) t := by
    intro y hy
    have ht : (⟨y.1,y.2.1⟩ : Index M) ∉ s := fun h => hy (Finset.mem_image_of_mem μ h)
    exact congrFun (hs _ ht) y.2.2
  obtain ⟨Ω, hΩ⟩ := M.comparison.2 (s.image μ)
  obtain ⟨g, hg, he⟩ := hΩ t supp
  exact ⟨g, ⟨Ω,hg⟩, congrArg (flatten M) (values_injective (data M.C) he)⟩

private theorem singleChart [DecidableEq J] (j : J) (f : Q.Family)
    (h : (fun _ : Unit => f j) ∈ (oneChart Q j).space) :
    (Pi.single j (f j) : Q.Family) ∈ Q.space := by
  obtain ⟨r, hr⟩ := h
  have hfull : (oneChart Q j).Full r (fun _ => f j) := hr
  refine ⟨r, ?_⟩
  change Q.Full r _
  constructor
  · intro k
    by_cases hk : k = j
    · subst k
      rw [Pi.single_eq_same]
      exact hfull.1 ()
    · rw [Pi.single_eq_of_ne hk]
      exact differentiable_const _
  · intro n
    obtain ⟨c,hc,hc'⟩ := hfull.2 n
    refine ⟨c,hc,fun k w => ?_⟩
    by_cases hk : k = j
    · subst k
      rw [Pi.single_eq_same]
      exact hc' () w
    · rw [Pi.single_eq_of_ne hk]
      simpa using hc

private theorem assemble (f : Q.Family) {s : Finset J} (hs : Supported Q s f)
    (h : ∀ j, (fun _ : Unit => f j) ∈ (oneChart Q j).space) : f ∈ Q.space := by
  classical
  have he : (∑ j ∈ s, (Pi.single j (f j) : Q.Family)) = f := by
    funext k
    rw [Finset.sum_apply]
    by_cases hk : k ∈ s
    · rw [Finset.sum_eq_single_of_mem k hk, Pi.single_eq_same]
      exact fun j _ hj => Pi.single_eq_of_ne (Ne.symm hj) _
    · rw [hs _ hk]
      exact Finset.sum_eq_zero fun j hj =>
        Pi.single_eq_of_ne (show k ≠ j from fun e => hk (e.symm ▸ hj)) _
  exact he ▸ Q.space.sum_mem (fun j _ => singleChart j f (h j))

namespace StableRows

private theorem chart (D : StableRows N Q) (t : B.test) (j : J) :
    (fun _ : Unit => D.read (B.ker.mkQ t) j) ∈ (oneChart Q j).space := by
  let T := (oneChart Q j).space.comap (LinearMap.proj t :
    (B.test → (oneChart Q j).Family) →ₗ[ℂ] (oneChart Q j).Family)
  let S : Set (B.test → (oneChart Q j).Family) := {f |
      ∃ a, ∃ c : AffineChange (data N.ordinary.C a) (oneChart Q j),
        f = fun g => c.raw ((data N.ordinary.C a).read (N.ordinary.Φ g a))}
  suffices Submodule.span ℂ S ≤ T from this (D.row j)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,c,rfl⟩
  let p := data N.ordinary.C a
  obtain ⟨r,hr⟩ := (show ↥p.space from N.ordinary.Φ t a).property
  exact ⟨r, c.full hr⟩

private theorem finiteSupport (D : StableRows N Q) (t : B.test)
    (ht : ∃ Ω, B.toTests.bounded Ω t) :
    ∃ s, Supported Q s (D.read (B.ker.mkQ t)) := by
  classical
  obtain ⟨Ω, hΩ⟩ := ht
  obtain ⟨s, hs⟩ := N.comparison.1 Ω
  have h := hs (B.ker.mkQ t) ⟨t,hΩ,rfl⟩
  have hf := s.finite_toSet.biUnion (fun i _ => D.finite i)
  refine ⟨hf.toFinset, fun j hj => ?_⟩
  funext z
  apply h (D.param ⟨j,z⟩)
  change N.ν _ ∉ s
  rw [D.type_eq]
  exact fun he => hj (hf.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨D.kind j,he,rfl⟩))

private theorem separates (D : StableRows N Q) : Function.Injective D.read := by
  intro x y h
  apply N.injective
  funext p
  obtain ⟨⟨j,z⟩, rfl⟩ := D.covers p
  exact congrFun (congrFun h j) z

end StableRows
end SimpleSpectrum

open SimpleSpectrum

theorem simpleTrace : SimpleTraceStatement := by
  intro H A U M B G V _ _ N J ι C D X Y R _ _ _ _ O L
  suffices Nonempty (Model C O B.Stable) from ⟨this, (H C).2 O this.some⟩
  refine ⟨{ transform := (flatten M).comp (M.Φ.comp L.source)
            realize := ?_
            transfer := L.transfer.comp L.source
            stable := B.ker.mkQ.comp L.target
            read := D.read
            separates := D.separates
            spectral := fun x => L.spectral (L.source x)
            invariant := L.invariant
            estimate := ?_
            finite := fun y => D.finiteSupport (L.target y) (L.compact y)
            rows := L.rows
            source_rows := L.source_rows
            target_rows := L.target_rows }⟩
  · intro f hi hp hs
    obtain ⟨g, hg, he⟩ := sourceImage L.weyl hi hp hs
    obtain ⟨x, rfl⟩ := L.contains g hg
    exact ⟨x, he⟩
  · intro y
    obtain ⟨s, hs⟩ := D.finiteSupport (L.target y) (L.compact y)
    exact assemble _ hs (D.chart (L.target y))

end Langlands.Stabilization.Global
