import Langlands.Stabilization.Geometric.Descent.PeriodTransfers

/-! # Test functions for the noncentral coefficient comparison -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange CoefficientFamilies

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    (q : GlobalCentralExtension G Q) {S : Finset (Place F)}
    {ζ : q.globalKernel.Character} {T : GeometricTests ζ S}
    (D : DistributionBasis ζ S T)

/-- The ordinary evaluations of the test vanish on central semisimple parts. -/
def AwayFromCentre (f : T.space) : Prop :=
  ∀ a : D.Γ, CentralΓ q D a → D.invariant a f = 0

/-- Local interpolation within a specified class of tests is needed only
at parts containing a noncentral label. -/
def VariesAway (U : Set T.space) : Prop :=
  ∀ p : ζ.Part S, elliptic.allowed p → (∃ i, ¬ CentralΓ q D ⟨p, i⟩) →
    ∀ f : T.space, ∃ X, T.Bounded X ∧ ∀ s : Finset D.Γ,
      ∃ g ∈ U, T.support g ⊆ X ∧ (f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
        ∀ a ∈ s, D.invariant a g = if a.1 = p then D.invariant a f else 0

variable {q D} {U : Set T.space}

private theorem evaluate_A {p : ζ.Part S} (d : D.U p) (f : T.space) :
    d.val f = ∑ i ∈ ((D.A p).repr d).support, (D.A p).repr d i * (D.A p i).val f := by
  have h := congrArg (fun x : D.U p => x.val f) ((D.A p).repr.symm_apply_apply d).symm
  simpa only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using h

theorem AwayFromCentre.extended {f : T.space} (hf : AwayFromCentre q D f)
    (d : D.ΔE) (hd : CentralΔE q D d) : D.endoscopic d f = 0 := by
  obtain ⟨p, j⟩ := d
  rw [DistributionBasis.endoscopic, evaluate_A]
  refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ (hf ⟨p, i⟩ (hd _ ?_))
  rw [DistributionBasis.transfer, Finsupp.support_embDomain]
  exact Finset.mem_map.mpr ⟨i, hi, rfl⟩

theorem NoncentralComparison.forms {C : CoefficientFamilies.{0,0,0,0} D}
    (hn : NoncentralComparison q C) (hw : ζ.WeylConstant S)
    (hi : C.EllipticInputs) (hs : C.FormSupport elliptic)
    (f : T.space) (hf : f ∈ T.adm) (ha : AwayFromCentre q D f) :
    C.endoscopicForm elliptic f = C.invariantForm elliptic f ∧
    ∀ h, f ∈ D.stablyNull → C.residualForm elliptic h f = 0 := by
  have hc := ((geometricExpansion C).2 hi).1
  have he := ((geometricExpansion C).1 elliptic hs).2.2.2.2.2 _ _ hc
  constructor
  · rw [he.2.1 f, he.1 f]
    apply finsum_mem_congr rfl
    intro a hm
    unfold endoscopicTerm invariantTerm
    by_cases hz : D.invariant a f = 0
    · rw [hz, mul_zero, mul_zero]
    have had := (((localization D).2.2 hw).1 a).mpr
      (PeriodTransfers.allowed_of_eval hw (D.A a.1 a.2) hf hz)
    exact congrArg (· * D.invariant a f) (hn.1 a hm had (fun h => hz (ha a h)))
  · intro h hnull
    rw [he.2.2.1 h f]
    apply finsum_mem_eq_zero_of_forall_eq_zero
    intro d hm
    unfold residualTerm
    by_cases hz : D.endoscopic d f = 0
    · rw [hz, mul_zero]
    have had := (((localization D).2.2 hw).2.1 d).mpr
      (PeriodTransfers.allowed_of_eval hw (D.B d.1 d.2) hf hz)
    exact mul_eq_zero_of_left (hn.2 h d hm had (fun e => hz (ha.extended d e))
      (fun e => hz (e.2 hnull))) _

/-- Isolate the block of one part using a finite test prescription that also
works for the kernel of stable orbital integrals. -/
theorem VariesAway.isolate (hv : VariesAway q D U)
    (d : D.Blocks) (hd : D.FiniteOnSupports d) (p : ζ.Part S) (hp : elliptic.allowed p)
    (hn : ∃ i, ¬ CentralΓ q D ⟨p, i⟩) (f : T.space) :
    ∃ g ∈ U, (f ∈ D.stablyNull → g ∈ D.stablyNull) ∧ D.blockSum d g = (d p).val f := by
  obtain ⟨X, hX, h⟩ := hv p hp hn f
  let s := (hd X hX).toFinset
  let t := fun r => ((D.A r).repr (d r)).support
  obtain ⟨g, hg, hgX, hgN, he⟩ := h ((insert p s).sigma t)
  have hval (r : ζ.Part S) (hr : r ∈ insert p s) :
      (d r).val g = if r = p then (d r).val f else 0 := by
    rw [evaluate_A _ g, evaluate_A _ f]
    by_cases hrp : r = p
    · rw [ite_eq_left hrp]
      refine Finset.sum_congr rfl fun i hi => congrArg (_ * ·) ?_
      exact (he ⟨r, i⟩ (Finset.mem_sigma.mpr ⟨hr, hi⟩)).trans (ite_eq_left hrp)
    · rw [ite_eq_right hrp]
      refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
      exact (he ⟨r, i⟩ (Finset.mem_sigma.mpr ⟨hr, hi⟩)).trans (ite_eq_right hrp)
  refine ⟨g, hg, hgN, ?_⟩
  unfold DistributionBasis.blockSum
  rw [finsum_eq_single _ p]
  · rw [hval p (Finset.mem_insert_self _ _), ite_eq_left rfl]
  intro r hrp
  by_cases hr : r ∈ s
  · rw [hval r (Finset.mem_insert_of_mem hr), ite_eq_right hrp]
  by_contra hne
  apply hr
  exact (hd X hX).mem_toFinset.mpr ⟨fun hz => hne (by rw [hz]; rfl),
    fun hdis => hne ((localization D).1 r _ _ (hdis.mono_left hgX))⟩

/-- Extraction in the other direction needs comparison on just a varying
class of tests. No assertion about the remaining central coefficients enters. -/
theorem VariesAway.extract (hv : VariesAway q D U)
    (C : CoefficientFamilies.{0,0,0,0} D) (hw : ζ.WeylConstant S)
    (hs : C.FormSupport elliptic) (hb : D.StableSpan)
    (ht : ∀ f ∈ U, C.endoscopicForm elliptic f = C.invariantForm elliptic f ∧
      ∀ h, f ∈ D.stablyNull → C.residualForm elliptic h f = 0) :
    NoncentralComparison q C := by
  let d := C.invariantBlocks elliptic - C.properSum elliptic
  have hi : D.FiniteOnSupports (C.invariantBlocks elliptic) := by
    intro X hX
    apply (hs.1 X hX).subset
    rintro p ⟨hp, hx⟩
    exact ⟨fun h => hp (by simp [invariantBlocks, h]), hx⟩
  have hr := (properExpansion C elliptic hs.2.1 hs.2.2).2.1
  have hd : D.FiniteOnSupports d := by
    intro X hX
    apply ((hi X hX).union (hr X hX)).subset
    rintro p ⟨hp, hx⟩
    by_cases ha : C.invariantBlocks elliptic p = 0
    · exact Or.inr ⟨fun h => hp (by simp [d, ha, h]), hx⟩
    exact Or.inl ⟨ha, hx⟩
  have hsum (f : T.space) : D.blockSum d f =
      C.invariantForm elliptic f - D.blockSum (C.properSum elliptic) f :=
    finsum_sub_distrib ((localization D).2.1 _ hi f).1 ((localization D).2.1 _ hr f).1
  constructor
  · rintro ⟨p, i⟩ _ ha hn
    by_cases h : G.toMultipleGroup.IsQuasiSplit
    · exact DFunLike.congr_fun ((coefficientRecursion C).2.2.2.2.1 h elliptic p).1 i
    have hp := (((localization D).2.2 hw).1 _).mp ha
    have hz : C.invariantBlocks elliptic p = C.properSum elliptic p := by
      apply sub_eq_zero.mp
      apply Subtype.ext
      apply LinearMap.ext
      intro f
      obtain ⟨g, hg, _, he⟩ := hv.isolate d hd p hp ⟨i, hn⟩ f
      change (d p).val f = 0
      rw [← he, hsum, ← (ht g hg).1, endoscopicForm, ite_eq_right h, sub_self]
    simp [aEndEll, aEll, endoscopicCoordinates, CoefficientFibre.endoscopicCoeff,
      h, ← hz, invariantBlocks]
  · rintro h ⟨p, j⟩ hj ha hn hout
    have hp := (((localization D).2.2 hw).2.1 _).mp ha
    have hn' : ∃ i, ¬ CentralΓ q D ⟨p, i⟩ := by
      by_contra! hall
      apply hn
      intro a hmem
      rw [DistributionBasis.transfer, Finsupp.support_embDomain] at hmem
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hmem
      exact hall i
    have hker : D.stablyNull ≤ LinearMap.ker (d p).val := by
      intro f hf
      obtain ⟨g, hg, hgN, he⟩ := hv.isolate d hd p hp hn' f
      rw [LinearMap.mem_ker, ← he, hsum]
      exact (ht g hg).2 h (hgN hf)
    have hspan := (hb p (d p)).mp hker
    rw [(D.B p).mem_span_image] at hspan
    by_contra hz
    exact hout ⟨hj, hspan (Finsupp.mem_support_iff.mpr hz)⟩

end Langlands.Stabilization.Geometric.Descent
