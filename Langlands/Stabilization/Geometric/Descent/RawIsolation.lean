import Langlands.Stabilization.Geometric.Descent.ActiveTransport
import Langlands.Stabilization.Geometric.Descent.ClassMass
import Langlands.Stabilization.Geometric.OrbitalSeparation
import Langlands.Stabilization.Geometric.WeylConstancyProof
import Langlands.Stabilization.Geometric.LocalizationProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Reading the raw invariant expansion at one admissible label -/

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

private theorem discrete_support (hs : C.FormSupport elliptic) :
    T.DiscreteIndices (Function.support C.aEll) := by
  intro X hX
  apply ((hs.1 X hX).toFinset.sigma fun p => (C.invariant elliptic p).support).finite_toSet.subset
  rintro ⟨p, j⟩ ⟨hj, hx⟩
  change C.invariant elliptic p j ≠ 0 at hj
  exact Finset.mem_sigma.mpr ⟨(hs.1 X hX).mem_toFinset.mpr
    ⟨fun hz => hj (by rw [hz]; rfl), hx⟩, Finsupp.mem_support_iff.mpr hj⟩

/-- Separate an admissible label on a discrete set, using only elliptic variation. -/
theorem separate (hv : A.LocalVariation elliptic) (ha : A.admissibleΓ e)
    (E : Set A.Γ) (hE : T.DiscreteIndices E) :
    ∃ g ∈ T.adm, A.invariant e g = 1 ∧ ∀ a ∈ E, a ≠ e → A.invariant a g = 0 := by
  obtain ⟨p, j⟩ := e
  let L : A.gamma p → Module.Dual ℂ T.space := fun i => (A.A p i).val
  have hi : LinearIndependent ℂ L :=
    (A.A p).linearIndependent.map' (A.U p).subtype (Submodule.ker_subtype _)
  obtain ⟨t, ht⟩ : ∃ t, L j t ≠ 0 := by
    by_contra! h
    exact hi.ne_zero j (LinearMap.ext h)
  have hh : ¬ Disjoint (T.support t) (χ.locus S p) := fun h => ht ((localization A).1 p _ t h)
  have hf : ((Function.Embedding.sigmaMk p) ⁻¹' E).Finite := by
    have h := hE (T.support t) ⟨{t}, by simp⟩
    exact (h.preimage_embedding (Function.Embedding.sigmaMk p)).subset fun _ h' => ⟨h', hh⟩
  let s := hf.toFinset.erase j
  let U := Submodule.span ℂ (L '' ↑s)
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image L)
  have hn : L j ∉ U := hi.notMem_span_image (by simp [s])
  have hd : L j ∉ U.dualCoannihilator.dualAnnihilator := by
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  rw [Submodule.mem_dualAnnihilator] at hd
  push Not at hd
  obtain ⟨b, hb, hnz⟩ := hd
  have allowed := (((localization A).2.2 (χ.weylConstant S)).1 _).mp ha
  obtain ⟨X, hX, vary⟩ := hv p allowed ((L j b)⁻¹ • b)
  obtain ⟨g, hg, hgX, _, he⟩ := vary (insert ⟨p, j⟩ (hE X hX).toFinset)
  refine ⟨g, hg, ?_, ?_⟩
  · rw [he _ (Finset.mem_insert_self _ _), ite_eq_left rfl, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hnz
  · rintro ⟨p', i⟩ hm hne
    by_cases hdis : Disjoint X (χ.locus S p')
    · exact (localization A).1 _ _ _ (hdis.mono_left hgX)
    rw [he _ (Finset.mem_insert_of_mem ((hE X hX).mem_toFinset.mpr ⟨hm, hdis⟩))]
    by_cases hpp : p' = p
    · subst p'
      have his : i ∈ s := Finset.mem_erase.mpr
        ⟨fun hij => hne (congrArg (Sigma.mk p) hij), hf.mem_toFinset.mpr hm⟩
      have hz := (Submodule.mem_dualCoannihilator b).mp hb (L i)
        (Submodule.subset_span (Set.mem_image_of_mem L his))
      rw [ite_eq_left rfl, map_smul, smul_eq_mul]
      exact mul_eq_zero_of_right _ hz
    · exact ite_eq_right hpp

theorem isolate (hv : A.LocalVariation elliptic) (ha : A.admissibleΓ e)
    (hs : C.FormSupport elliptic) (E : Set A.Γ) (hE : T.DiscreteIndices E) :
    ∃ g ∈ T.adm, C.invariantForm elliptic g = C.aEll e ∧ A.invariant e g = 1 ∧
      ∀ a ∈ E, a ≠ e → A.invariant a g = 0 := by
  have hd : T.DiscreteIndices (E ∪ Function.support C.aEll) := by
    intro X hX
    apply ((hE X hX).union (discrete_support hs X hX)).subset
    rintro a ⟨h | h, hh⟩
    · exact Or.inl ⟨h, hh⟩
    · exact Or.inr ⟨h, hh⟩
  obtain ⟨g, hg, he, hz⟩ := separate hv ha _ hd
  refine ⟨g, hg, ?_, he, fun a h => hz a (.inl h)⟩
  have hf : A.FiniteOnSupports (C.invariantBlocks elliptic) := by
    intro X hX
    apply (hs.1 X hX).subset
    rintro p ⟨hp, hx⟩
    exact ⟨fun h => hp (by simp [CoefficientFamilies.invariantBlocks, h]), hx⟩
  rw [CoefficientFamilies.invariantForm, (((localization A).2.1 _ hf g).2 A.A).2]
  have hterm (a : A.Γ) : A.summand (C.invariantBlocks elliptic) A.A g a =
      C.aEll a * A.invariant a g := by
    unfold DistributionBasis.summand CoefficientFamilies.invariantBlocks
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [finsum_eq_single _ e, hterm, he, mul_one]
  intro a h
  rw [hterm]
  by_cases h' : C.aEll a = 0
  · rw [h', zero_mul]
  rw [hz a (.inr h') h, mul_zero]

/-- A measured row eligible to contribute on admissible tests. -/
def Contributes (f : RawInvariant χ S) (K : ∀ i, Levels (G.component i).G)
    (y : InvariantRow A) : Prop :=
  f.Realized y ∧ y.rep.pair.Meets S (K y.rep.i) ∧
    invariantWeight (G.component y.rep.i).reductive S (K y.rep.i) y.rep.s ≠ 0 ∧
    y.raw ≠ 0 ∧ A.admissibleΓ y.label

/-- The invariant elliptic expansion evaluated on admissible tests. Only rows
visible on the given test must be represented in the finite sum. -/
structure TestExpansion (f : RawInvariant χ S) (C : CoefficientFamilies.{u,v,w,r} A)
    (K : ∀ i, Levels (G.component i).G) : Prop where
  discrete : T.DiscreteIndices {a | ∃ y : InvariantRow A, f.Contributes K y ∧ y.label = a}
  expands : ∀ t ∈ T.adm, ∃ s : Finset (InvariantRow A),
    (∀ y ∈ s, f.Contributes K y) ∧
    (∀ y ∈ s, ∀ z ∈ s, SameRationalClass q S K y.key z.key → y = z) ∧
    (∀ y : InvariantRow A, f.Contributes K y → OrbitalLift.value y.measure t ≠ 0 →
      ∃ z ∈ s, SameRationalClass q S K y.key z.key) ∧
    C.invariantForm elliptic t = ∑ y ∈ s,
      (Nat.card (y.rep.pair.unitStabilizer S q.kernel (K y.rep.i)) : ℂ)⁻¹ *
        y.raw * OrbitalLift.value y.measure t

/-- A single admissible test exhibits all contributing classes over `e`,
even if no uniform finite set of rows works for all tests. -/
theorem TestExpansion.atLabel (h : f.TestExpansion C K) (hv : A.LocalVariation elliptic)
    (ha : A.admissibleΓ e) (hs : C.FormSupport elliptic) :
    ∃ s : Finset (InvariantRow A),
      (∀ y ∈ s, f.Contributes K y ∧ y.label = e) ∧
      (∀ y ∈ s, ∀ z ∈ s, SameRationalClass q S K y.key z.key → y = z) ∧
      (∀ y : InvariantRow A, f.Contributes K y → y.label = e →
        ∃ z ∈ s, SameRationalClass q S K y.key z.key) ∧
      C.aEll e = ∑ y ∈ s, y.mass K := by
  obtain ⟨g, hg, hform, he, hzero⟩ := isolate hv ha hs _ h.discrete
  obtain ⟨s, hrows, hu, hc, hsum⟩ := h.expands g hg
  have hval (y : InvariantRow A) : OrbitalLift.value y.measure g =
      (y.ratio : ℂ) * A.invariant y.label g := y.realizes.value_eq g
  refine ⟨s.filter (fun y => y.label = e), ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨hrows y (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  · intro y hy z hz
    exact hu y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1
  · intro y hy hye
    have hn : OrbitalLift.value y.measure g ≠ 0 := by
      rw [hval, hye, he, mul_one]
      exact y.ratio.ne_zero
    obtain ⟨z, hz, hyz⟩ := hc y hy hn
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, hyz.label_eq.symm.trans hye⟩, hyz⟩
  · rw [← hform, hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hval]
    by_cases hye : y.label = e
    · rw [ite_eq_left hye, hye, he, mul_one]
      rfl
    · rw [ite_eq_right hye, hzero y.label ⟨y, hrows y hy, rfl⟩ hye, mul_zero, mul_zero]

end RawInvariant
end Langlands.Stabilization.Geometric.Descent
