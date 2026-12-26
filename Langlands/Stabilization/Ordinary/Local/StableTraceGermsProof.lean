import Langlands.Stabilization.Ordinary.Local.StableTraceGerms
import Langlands.Stabilization.Ordinary.Local.StableOrbitalMatchingProof
import Langlands.Stabilization.Ordinary.Local.LeviOrbitalDetectionProof
import Langlands.Stabilization.Ordinary.Local.OrbitalTraceParameterProof
import Langlands.Stabilization.Ordinary.Local.FinitePlaceGermLiftingProof
import Langlands.Global.CompletionPadic
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.Stabilization.Geometric.KGroupCentre

/-! # Clopen localization of stable orbital distributions on a rational Levi -/

open CategoryTheory Filter Topology Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

private theorem clopen_trace_box {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
    {J : Type s} {c : J → AtPlace F (Sum.inr v)} {V : Set (J → AtPlace F (Sum.inr v))}
    (hV : V ∈ 𝓝 c) : ∃ U, IsClopen U ∧ c ∈ U ∧ U ⊆ V := by
  have hdim : ZeroDimensionalSpace (AtPlace F (Sum.inr v)) := by
    let : ValuativeRel (FiniteCompletion F v) := (CompletionPadic.topologicalData v).valuativeRel
    have : IsNonarchimedeanLocalField (FiniteCompletion F v) := (CompletionPadic.topologicalData v).localField
    have : TotallyDisconnectedSpace (FiniteCompletion F v) :=
      Langlands.LocalField.nonarchimedeanLocalFieldTotallyDisconnected _
    exact inferInstanceAs (ZeroDimensionalSpace (FiniteCompletion F v))
  obtain ⟨U, ⟨W, S, hW, rfl⟩, hU, hsub⟩ := (isTopologicalBasis_pi
    (fun _ : J => isTopologicalBasis_isClopen (X := AtPlace F (Sum.inr v)))).mem_nhds_iff.mp hV
  refine ⟨_, ?_, hU, hsub⟩
  rw [Set.pi_def]
  exact S.finite_toSet.isClopen_biInter fun i hi => (show IsClopen (W i) from hW i hi).preimage
    (continuous_apply i)

private theorem cut_image_zero {A B : Tests.{0,0}} {Y : Type s} {p : A.Index → Y}
    {q : B.Index → Y} {T : A.Q →ₗ[ℂ] B.Q} {m : Matching A B}
    (ht : m.IsTransfer T) (hd : m.Determines)
    (hs : ∀ k : m.regular, ∀ i ∈ (m.coeff k).support, p i = q k.val)
    {U : Set Y} {a b : A.Q} (hz : ∀ k, q k ∈ U → B.eval k (T a) = 0)
    (hb : ∀ i, (p i ∈ U → A.eval i b = A.eval i a) ∧ (p i ∉ U → A.eval i b = 0)) :
    T b = 0 := by
  apply hd.eq_of_eval_eq
  intro k
  have row (z : A.Q) : B.eval k.val (T z) =
      ∑ i ∈ (m.coeff k).support, m.coeff k i * A.eval i z := by
    change T.dualMap (B.eval k.val) z = _
    rw [dualMap_eval ht k]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [map_zero, row]
  by_cases hk : q k.val ∈ U
  · rw [← hz k.val hk, row]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hb i).1 (by rwa [hs k i hi])]
  · apply Finset.sum_eq_zero
    intro i hi
    rw [(hb i).2 (by rwa [hs k i hi]), mul_zero]

private theorem stable_duality {A B : Tests.{0,0}} {T : A.Q →ₗ[ℂ] B.Q}
    {L : Filter A.Index} {L' : Filter B.Index} (R : Set B.Index)
    (hd : Detects B L' R)
    (he : vanishing A L ⊔ LinearMap.ker T = (vanishing B L').comap T) :
    (∀ f : A.Q, (∀ᶠ k in L', k ∈ R → B.eval k (T f) = 0) ↔
      ∃ g : A.Test, T (A.classOf g) = 0 ∧ ∀ δ ∈ geometricAt A L, δ f = δ (A.classOf g)) ∧
    geometricAt A L ⊓ (LinearMap.ker T).dualAnnihilator = (geometricAt B L').map T.dualMap := by
  constructor
  · intro f
    constructor
    · intro hf
      have hf' : f ∈ vanishing A L ⊔ LinearMap.ker T := by rw [he]; exact hd _ hf
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hf'
      obtain ⟨g, rfl⟩ := A.kernel.mkQ_surjective y
      refine ⟨g, hy, fun δ hδ => ?_⟩
      rw [map_add, (Submodule.mem_dualAnnihilator δ).mp hδ _ hx, zero_add]
      rfl
    · rintro ⟨g, hg, heq⟩
      have hf : f - A.classOf g ∈ vanishing A L := by
        apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
        intro δ hδ
        rw [map_sub, heq δ hδ, sub_self]
      have hf' : f ∈ (vanishing B L').comap T := by
        rw [← he]
        exact Submodule.mem_sup.mpr ⟨_, hf, _, LinearMap.mem_ker.mpr hg, sub_add_cancel _ _⟩
      exact (show ∀ᶠ k in L', B.eval k (T f) = 0 from hf').mono fun _ hk _ => hk
  · have hker : (vanishing B L').comap T = LinearMap.ker ((vanishing B L').mkQ.comp T) := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rw [geometricAt, geometricAt, ← Submodule.dualAnnihilator_sup_eq, he, hker,
      ← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      ← (vanishing B L').range_dualMap_mkQ_eq, ← LinearMap.range_comp]
    rfl

theorem stableTraceGerms : StableTraceGermsStatement.{s} := by
  intro F _ _ v H G j hj m hc hm D J n ρ hZ p R A B
  let π := fun i => orbitalTraces (H.C i) (n i) (ρ i)
  have hp (i) := orbitalTraceParameter _ (H.C i) J (n i) (ρ i)
  have hcont (i) : Continuous (fun a : H.Reg i => p ⟨i, a⟩) :=
    (hp i).1.comp continuous_subtype_val
  obtain ⟨hd, hdet, T, ht, _, he, _, hinv⟩ :=
    stableOrbitalMatching.{s} F (Sum.inr v) H m hc D
  obtain ⟨hs, hnear⟩ := hinv _ p (fun i x y h => (hp i).2.1 x.val y.val h)
  refine ⟨T, ht, he, ?_⟩
  intro c L
  have hdetR : Detects B L R :=
    (leviOrbitalDetection F (Sum.inr v) H G j hj m hc hm _ p hcont c).2 D
  have hsup : vanishing A L ⊔ LinearMap.ker T = (vanishing B L).comap T := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro f hf
        exact (hnear (𝓝 c)).1.transfer_vanishing ht (hdet L) hf
      · intro f hf
        change T f ∈ vanishing B L
        rw [LinearMap.mem_ker.mp hf]
        exact Submodule.zero_mem _
    · intro f hf
      have hv : ∀ᶠ k in classFilter p c, B.eval k (T f) = 0 := hf
      obtain ⟨V, hV, hsub⟩ := mem_comap.mp hv
      obtain ⟨U, hU, hcu, hUV⟩ := clopen_trace_box v hV
      obtain ⟨b, hb⟩ := finitePlace_cut m hc π (fun i => (hp i).1)
        (fun i z => (hp i).2.2.2.2 _ (hZ i z)) (fun i => (hp i).2.2.2.1) U hU f
      have hzero : T b = 0 := cut_image_zero (A := A) (B := B)
        (Y := J → AtPlace F (Sum.inr v)) (p := p) (q := p) (a := f) (U := U) ht hd hs
        (fun _ hk => hsub (hUV hk)) hb
      refine Submodule.mem_sup.mpr ⟨f - b, ?_, b, LinearMap.mem_ker.mpr hzero, sub_add_cancel _ _⟩
      change ∀ᶠ k in classFilter p c, A.eval k (f - b) = 0
      filter_upwards [preimage_mem_comap (m := p) (hU.isOpen.mem_nhds hcu)] with k hk
      rw [map_sub, (hb k).1 hk, sub_self]
  have hdual := stable_duality R hdetR hsup
  refine ⟨fun f => ?_, hdual.2⟩
  refine (hdual.1 f).trans (exists_congr fun g => and_congr_left' ?_)
  exact iff_of_eq (congrArg (· = 0) (he g))

end Langlands.Stabilization.Ordinary.Local
