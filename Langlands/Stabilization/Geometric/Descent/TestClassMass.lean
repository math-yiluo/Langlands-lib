import Langlands.Stabilization.Geometric.Descent.RawIsolation
import Langlands.Stabilization.Geometric.Descent.MassLabel
import Langlands.Stabilization.Geometric.AdmissibleTraceConstruction

/-! # From tests to a finitely supported mass on simultaneous rational classes -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange SimultaneousClass

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {f : RawInvariant χ S}
    {C : CoefficientFamilies.{u,v,w,r} A}

namespace RawInvariant

/-- No extra mass on classes that admit no contributing measured row. -/
structure SupportedMass (f : RawInvariant χ S) (m : ↥(atLabel q e K) → ℂ) : Prop
    extends f.ClassMass m where
  represented : ∀ c, m c ≠ 0 → ∃ (y : InvariantRow A) (hy : y.label = e)
    (hm : y.rep.pair.Meets S (K y.rep.i)), f.Contributes K y ∧ ofRow y hy hm = c

theorem SupportedMass.unique {m n : ↥(atLabel q e K) → ℂ}
    (hm : f.SupportedMass m) (hn : f.SupportedMass n) : m = n := by
  have eq_on {a b : ↥(atLabel q e K) → ℂ} (ha : f.SupportedMass a)
      (hb : f.SupportedMass b) (c) (hc : a c ≠ 0) : a c = b c := by
    obtain ⟨y, hy, ht, hr, rfl⟩ := ha.represented c hc
    exact (ha.value y hy ht hr.1 hr.2.2.1).trans (hb.value y hy ht hr.1 hr.2.2.1).symm
  funext c
  by_cases h : m c = 0
  · by_cases h' : n c = 0
    · exact h.trans h'.symm
    exact (eq_on hn hm c h').symm
  exact eq_on hm hn c h

/-- The test expansion determines a finite sum of class masses without
requiring that all rational classes at the label form a finite set. -/
theorem TestExpansion.classMass (h : f.TestExpansion C K) (hv : A.LocalVariation elliptic)
    (ha : A.admissibleΓ e) (hs : C.FormSupport elliptic) (hag : f.AgreesOver (q := q) e K) :
    ∃! m : ↥(SimultaneousClass.atLabel q e K) → ℂ,
      f.SupportedMass m ∧ (Function.support m).Finite ∧ C.aEll e = ∑ᶠ c, m c := by
  obtain ⟨s, hr, hu, hc, he⟩ := h.atLabel hv ha hs
  let k : ↥s → ↥(SimultaneousClass.atLabel q e K) :=
    fun i => ofRow i.val (hr i.val i.property).2 (hr i.val i.property).1.2.1
  have hi : Function.Injective k := by
    intro i j hij
    exact Subtype.ext (hu _ i.property _ j.property (ofPair_eq_iff.mp (congrArg Subtype.val hij)))
  let m : ↥(SimultaneousClass.atLabel q e K) → ℂ :=
    fun c => if h : c ∈ Set.range k then h.choose.val.mass K else 0
  have hm : Function.support m ⊆ Set.range k := by
    intro c hmc
    by_contra hn
    exact hmc (dite_eq_right hn)
  have hrep (c) (hn : m c ≠ 0) : ∃ (y : InvariantRow A) (hy : y.label = e)
      (ht : y.rep.pair.Meets S (K y.rep.i)), f.Contributes K y ∧ ofRow y hy ht = c := by
    obtain ⟨i, rfl⟩ := hm hn
    have hr' := hr _ i.property
    exact ⟨i.val, hr'.2, hr'.1.2.1, hr'.1, rfl⟩
  suffices hclass : f.SupportedMass m by
    refine ⟨m, ⟨hclass, (Set.finite_range k).subset hm, ?_⟩, fun _ hn => hn.1.unique hclass⟩
    rw [he, ← Finset.sum_attach]
    exact ((finsum_emb_domain' hi (fun i => i.val.mass K)).trans
      (finsum_eq_sum_of_fintype _)).symm
  refine ⟨⟨?_, ?_⟩, hrep⟩
  · intro c hw
    by_contra hn
    obtain ⟨i, rfl⟩ := hm hn
    exact (hr i.val i.property).1.2.2.1 hw
  · intro y hy hmeets hyf hw
    by_cases hmem : ofRow (q := q) y hy hmeets ∈ Set.range k
    · rw [show m (ofRow y hy hmeets) = hmem.choose.val.mass K from dite_eq_left hmem]
      have hz := (hr _ hmem.choose.property).1
      have hz' : SameRationalClass q S K hmem.choose.val.key y.key :=
        ofPair_eq_iff.mp (congrArg Subtype.val hmem.choose_spec)
      exact hag _ _ (congrArg A.semisimple hz'.label_eq |>.trans (congrArg A.semisimple hy))
        hz.1 hyf hz.2.1 hmeets hz' hz.2.2.1
    · have hy0 : y.raw = 0 := by
        by_contra hn
        obtain ⟨z, hz, hyz⟩ := hc y ⟨hyf, hmeets, hw, hn, hy.symm ▸ ha⟩ hy
        exact hmem ⟨⟨z, hz⟩, Subtype.ext (ofPair_eq_iff.mpr hyz).symm⟩
      rw [show m (ofRow y hy hmeets) = 0 from dite_eq_right hmem,
        InvariantRow.mass, hy0, mul_zero, zero_mul]

end RawInvariant

namespace MeasuredOrbit

variable {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved} {B : W.RawFamilies}
    {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases}

theorem massLabel_of_tests (hex : (B.a h).TestExpansion C (B.K h))
    (hv : A.LocalVariation elliptic) (ha : A.admissibleΓ e)
    (hag : (B.a h).AgreesOver (q := q) e (B.K h))
    (U : SystemCover B h (A.semisimple e).asOrbital) : MassLabel B h e := by
  obtain ⟨m, ⟨hm, hfin, hsum⟩, _⟩ := hex.classMass hv ha (W.formSupport h elliptic) hag
  exact ⟨ha, hag, U.presentation ((A.semisimple e).semisimple_asOrbital A),
    m, hm.toClassMass, hfin, hsum⟩

theorem liftSum_of_tests (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hex : (B.a h).TestExpansion C (B.K h)) (hv : A.LocalVariation elliptic)
    (ha : A.admissibleΓ e) (hag : (B.a h).AgreesOver (q := q) e (B.K h))
    (U : SystemCover B h (A.semisimple e).asOrbital) :
    ∀ a : χ.OrbitalClass S, A.orbital a = e → LiftSum B h a :=
  ((massLabel_iff hp).mp (massLabel_of_tests hex hv ha hag U)).2.2.2

end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent
