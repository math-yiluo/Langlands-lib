import Langlands.Stabilization.Ordinary.Local.TraceGermLifts
import Langlands.Stabilization.Ordinary.Local.TraceStableRowsProof
import Langlands.Stabilization.Ordinary.Local.LeviOrbitalDetectionProof
import Langlands.Stabilization.Ordinary.Local.GeometricRegularTransportProof

/-! # Lifting with a prescribed neighborhood of the support -/

open CategoryTheory Filter Topology Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

section Support

variable {A : Tests.{0,0}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {C U : Set Y} {s : A.Index → A.Index →₀ ℂ} {R : Set A.Index}

private theorem support_mono (A : Tests.{0,0}) (p : A.Index → Y) :
    Monotone (fun U => (supportedOn A p U : Set (Dist A))) := by
  intro U V huv
  suffices supportedOn A p U ≤ supportedOn A p V from this
  exact iSup_le fun c => le_iSup (fun z : V => geometricAt A (classFilter p z.val))
    ⟨c.val, huv c.property⟩

private theorem eval_supported {i : A.Index} (hi : p i ∈ U) :
    A.eval i ∈ supportedOn A p U := by
  apply Submodule.mem_iSup_of_mem (p := fun c : U => geometricAt A (classFilter p c.val))
    ⟨p i, hi⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp
    (show {j | A.eval j f = 0} ∈ classFilter p (p i) from hf)
  have hv : p i ∈ V := mem_of_mem_nhds hV
  exact hsub (show i ∈ p ⁻¹' V from hv)

private theorem vanish_on_support {f : A.Q}
    (hf : ∀ c ∈ C, f ∈ vanishing A (classFilter p c)) :
    ∀ δ ∈ supportedOn A p C, δ f = 0 := by
  have h : supportedOn A p C ≤ LinearMap.ker (Module.Dual.eval ℂ A.Q f) := by
    refine iSup_le fun c δ hδ => ?_
    exact (Submodule.mem_dualAnnihilator δ).mp hδ _ (hf c.val c.property)
  exact fun _ hδ => h hδ

private theorem projection_rep (A : Tests.{0,0}) (p : A.Index → Y) (C : Set Y) :
    ShalikaRepresentative A p C (shalikaProjection A p C) := by
  let K := vanishing A (regularNear A p C)
  let a := K.mkQ.exists_rightInverse_of_surjective K.range_mkQ
  let t := a.choose.comp K.mkQ
  have hzero (f : A.Q) (hf : f ∈ K) : t f = 0 := by
    change a.choose (Submodule.Quotient.mk f) = 0
    rw [(Submodule.Quotient.mk_eq_zero K).mpr hf, map_zero]
  constructor
  · rintro _ ⟨δ, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).mpr fun f hf => ?_
    change δ (t f) = 0
    rw [hzero f hf, map_zero]
  · intro f
    have hk : t f - f ∈ K := by
      apply (Submodule.Quotient.mk_eq_zero K).mp
      change K.mkQ (t f - f) = 0
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun a.choose_spec (K.mkQ f)
    obtain ⟨V, hV, hv⟩ := mem_comap.mp
      (show {i | A.eval i (t f - f) = 0} ∈ regularNear A p C from hk)
    have hi : interior V ∈ 𝓝ˢ C := isOpen_interior.mem_nhdsSet.mpr
      (subset_interior_iff_mem_nhdsSet.mpr hV)
    apply (eventually_lift'_iff (support_mono A p)).mpr
    refine ⟨interior V, hi, fun δ hδ => ?_⟩
    have hz : δ (t f - f) = 0 := vanish_on_support (A := A) (p := p) (C := interior V)
      (fun c hc => mem_comap.mpr ⟨V, mem_interior_iff_mem_nhds.mp hc, hv⟩) δ hδ
    rw [map_sub, sub_eq_zero] at hz
    exact hz

private theorem lifts_of_annihilation [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
    {D H : Submodule ℂ (Dist A)} {g : Dist A →ₗ[ℂ] Dist A} (hg : ShalikaRepresentative A p C g)
    (h : ∀ f : A.Q, (∀ᶠ δ in nearClasses A p C, δ ∈ D → δ f = 0) → ∀ τ ∈ H, τ f = 0) :
    HasGermLifts A p C D H g := by
  intro S hS τ hτ
  obtain ⟨U, hU, hsub⟩ := (mem_lift'_sets (support_mono A p)).mp hS
  let W := (D ⊓ supportedOn A p U).map g
  have : FiniteDimensional ℂ (geometricAt A (regularNear A p C)) :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing A (regularNear A p C))).mpr inferInstance
  have : FiniteDimensional ℂ W :=
    Submodule.finiteDimensional_of_le (LinearMap.map_le_range.trans hg.1)
  have hw : τ ∈ W.dualCoannihilator.dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).mpr fun f hf => h f ?_ τ hτ
    have hu : (supportedOn A p U : Set (Dist A)) ∈ nearClasses A p C := mem_lift' hU
    filter_upwards [hu, hg.2 f] with δ hδ he hd
    exact he.symm.trans ((Submodule.mem_dualCoannihilator f).mp hf _ ⟨δ, ⟨hd, hδ⟩, rfl⟩)
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hw
  obtain ⟨δ, hδ, he⟩ := hw
  exact ⟨δ, hδ.1, hsub hδ.2, he⟩

private theorem stable_row_mem {D : Submodule ℂ (Dist A)} {i : A.Index}
    (h : ∀ j ∈ (s i).support, A.eval j ∈ D) : stableRow A s i ∈ D := by
  change (∑ j ∈ (s i).support, s i j • A.eval j) ∈ D
  exact D.sum_mem fun j hj => D.smul_mem _ (h j hj)

private theorem stable_row_congr {i : A.Index} {f f' : A.Q}
    (h : ∀ j ∈ (s i).support, A.eval j f = A.eval j f') :
    stableRow A s i f = stableRow A s i f' := by
  rw [stableRow, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j hj => congrArg (fun z : ℂ => s i j • z) (h j hj)

private theorem stable_vanish_support (hcut : StableCutoffs A s p C) (f : A.Q)
    (hf : ∀ c ∈ C, ∀ᶠ i in classFilter p c, stableRow A s i f = 0) :
    ∀ τ ∈ supportedOn A p C ⊓ stableDual A s, τ f = 0 := by
  let V := (p '' {i | stableRow A s i f ≠ 0})ᶜ
  have hV : V ∈ 𝓝ˢ C := by
    apply mem_nhdsSet_iff_forall.mpr
    intro c hc
    obtain ⟨U, hU, hu⟩ := mem_comap.mp (hf c hc)
    apply mem_of_superset hU
    rintro _ hx ⟨i, hi, rfl⟩
    exact hi (hu (show i ∈ p ⁻¹' U from hx))
  obtain ⟨W, hW, hWV, hrow, htest⟩ := hcut V hV
  obtain ⟨b, hb, hb'⟩ := htest f
  have hz : b ∈ stableKernel A s := by
    refine (Submodule.mem_iInf _).mpr fun i => LinearMap.mem_ker.mpr ?_
    by_cases hi : p i ∈ W
    · have he : stableRow A s i b = stableRow A s i f :=
        stable_row_congr fun j hj => hb j ((hrow i j hj).mpr hi)
      exact he.trans (Classical.byContradiction fun hn => hWV hi ⟨i, hn, rfl⟩)
    · have he : stableRow A s i b = stableRow A s i 0 :=
        stable_row_congr fun j hj => (hb' j (mt (hrow i j hj).mp hi)).trans (map_zero _).symm
      exact he.trans (map_zero _)
  have hv (c) (hc : c ∈ C) : f - b ∈ vanishing A (classFilter p c) := by
    have h : p ⁻¹' W ∈ classFilter p c := preimage_mem_comap (mem_nhdsSet_iff_forall.mp hW _ hc)
    change ∀ᶠ i in classFilter p c, A.eval i (f - b) = 0
    filter_upwards [h] with i hi
    rw [map_sub, hb i hi, sub_self]
  intro τ hτ
  have he := vanish_on_support hv τ hτ.1
  rwa [map_sub, (Submodule.mem_dualAnnihilator _).mp hτ.2 _ hz, sub_zero] at he

private theorem regular_lifts [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
    {g : Dist A →ₗ[ℂ] Dist A} (hg : ShalikaRepresentative A p C g)
    (hd : ∀ c ∈ C, Detects A (classFilter p c) R) :
    HasGermLifts A p C (regularSpan A R) (supportedOn A p C) g := by
  apply lifts_of_annihilation hg
  intro f hf
  obtain ⟨U, hU, hu⟩ := (eventually_lift'_iff (support_mono A p)).mp hf
  apply vanish_on_support
  intro c hc
  apply hd c hc
  have h : p ⁻¹' U ∈ classFilter p c := preimage_mem_comap (mem_nhdsSet_iff_forall.mp hU _ hc)
  filter_upwards [h] with i hi hr
  exact hu (A.eval i) (eval_supported (A := A) (p := p) (i := i) hi)
    (Submodule.subset_span ⟨i, hr, rfl⟩)

private theorem stable_lifts [FiniteDimensional ℂ (LocalTests A (regularNear A p C))]
    {g : Dist A →ₗ[ℂ] Dist A} (hg : ShalikaRepresentative A p C g)
    (hcut : StableCutoffs A s p C) (hp : ∀ i, ∀ j ∈ (s i).support, p j = p i)
    (hd : ∀ c ∈ C, ∀ f : A.Q, (∀ᶠ i in classFilter p c, i ∈ R → stableRow A s i f = 0) →
      ∀ᶠ i in classFilter p c, stableRow A s i f = 0) :
    HasGermLifts A p C (stableSpan A s R) (supportedOn A p C ⊓ stableDual A s) g := by
  apply lifts_of_annihilation hg
  intro f hf
  obtain ⟨U, hU, hu⟩ := (eventually_lift'_iff (support_mono A p)).mp hf
  apply stable_vanish_support hcut
  intro c hc
  apply hd c hc
  have h : p ⁻¹' U ∈ classFilter p c := preimage_mem_comap (mem_nhdsSet_iff_forall.mp hU _ hc)
  filter_upwards [h] with i hi hr
  refine hu (stableRow A s i) (stable_row_mem ?_) (Submodule.subset_span ⟨i, hr, rfl⟩)
  intro j hj
  apply eval_supported
  rw [hp i j hj]
  exact hi

end Support

/-- Both regular spans satisfy the lifting requirements for comparison of
weighted germs at compact sets of trace parameters. -/
theorem traceGermLifts : TraceGermLiftsStatement.{s} := by
  intro F _ _ v H G j hj m hc hm D J n ρ hZ p R A s
  let B := m.stableTests hc D
  obtain ⟨_, _, T, ht, _⟩ := stableOrbitalMatching.{0} F (Sum.inr v) H m hc D
  obtain ⟨he, _, hs, _⟩ := traceStableRows.{0}.1 F (Sum.inr v) H m hc D T ht
  have hp (i) := orbitalTraceParameter _ (H.C i) J (n i) (ρ i)
  have hcont (i) : Continuous (fun a : H.Reg i => p ⟨i, a⟩) :=
    (hp i).1.comp continuous_subtype_val
  have hdet (c) := leviOrbitalDetection F (Sum.inr v) H G j hj m hc hm _ p hcont c
  constructor
  · have hreg : ∀ i (x y : H.Reg i), geometricConjugate (Iso.refl (H.C i).G) x.val y.val →
        (Sigma.mk i y ∈ R) = (Sigma.mk i x ∈ R) := by
      intro i x y hxy
      exact propext (geometricRegularTransport _ (H.C i) (G i) (j i) _ _
        x.property.1 y.property.1 hxy).symm
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    constructor
    · apply stable_row_mem
      intro k hk
      have hr : (k ∈ R) = (i ∈ R) := stableRows_support m hc D Prop
        (fun a => a ∈ R) hreg ⟨i, Set.mem_univ _⟩ k hk
      exact Submodule.subset_span ⟨k, hr.mpr hi, rfl⟩
    · exact hs.ge ⟨B.eval i, (he i).symm⟩
  intro C hC
  refine ⟨projection_rep A p C, ?_⟩
  intro hfd g hg
  refine ⟨regular_lifts hg (fun c _ => (hdet c).1), ?_⟩
  apply stable_lifts hg (traceStableRows.2 F v H m hc D J n ρ hZ C hC)
  · intro i k hk
    exact stableRows_support m hc D _ p (fun i x y h => (hp i).2.1 x.val y.val h)
      ⟨i, Set.mem_univ _⟩ k hk
  · intro c _ f hf
    have hz : T f ∈ vanishing B (classFilter p c) := by
      apply (hdet c).2 D
      exact hf.mono fun i hi hr => (LinearMap.congr_fun (he i).symm f).trans (hi hr)
    exact (show ∀ᶠ i in classFilter p c, B.eval i (T f) = 0 from hz).mono fun i hi =>
      (LinearMap.congr_fun (he i) f).trans hi

end Langlands.Stabilization.Ordinary.Local
