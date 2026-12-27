import Langlands.Stabilization.Geometric.Descent.StablePeriodCancellation

/-! # Isolating one extended elliptic residual term -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod GeometricRange TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}

section Separation

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ S}
    {A : DistributionBasis ζ S T} (C : CoefficientFamilies.{0,0,0,0} A)

/-- Keep the selected evaluation even if its coefficient is zero. At the
other indices only the products of coefficient and evaluation must vanish. -/
def residualTests (e : A.ΔE) : Set T.space :=
  {g | A.endoscopic e g = 1 ∧ ∀ a ≠ e, C.residualTerm elliptic g a = 0}

private theorem separate_part (p : ζ.Part S) (j : A.delta p) :
    ∃ f : T.space, (A.B p j).val f = 1 ∧ ∀ i ∈ (C.residualCoordinates elliptic p).support,
      i ≠ j → (A.B p i).val f = 0 := by
  let v : A.delta p → Module.Dual ℂ T.space := fun i => (A.B p i).val
  have hv : LinearIndependent ℂ v :=
    (A.B p).linearIndependent.map' (A.U p).subtype (Submodule.ker_subtype _)
  let s := (C.residualCoordinates elliptic p).support.erase j
  let E := Submodule.span ℂ (v '' ↑s)
  have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image v)
  have hn : v j ∉ E := hv.notMem_span_image (by simp [s])
  have hd : v j ∉ E.dualCoannihilator.dualAnnihilator := by
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  rw [Submodule.mem_dualAnnihilator] at hd
  push Not at hd
  obtain ⟨f, hf, hne⟩ := hd
  refine ⟨(v j f)⁻¹ • f, ?_, fun i hi hij => ?_⟩
  · exact (map_smul (v j) _ _).trans (inv_mul_cancel₀ hne)
  · have hz := (Submodule.mem_dualCoannihilator f).mp hf (v i)
      (Submodule.subset_span (Set.mem_image_of_mem v (show i ∈ s from Finset.mem_erase.mpr ⟨hij, hi⟩)))
    exact (map_smul (v i) _ _).trans (by rw [hz, smul_zero])

private theorem evaluate {p : ζ.Part S} (d : A.U p) (g : T.space) :
    d.val g = ∑ i ∈ ((A.A p).repr d).support, (A.A p).repr d i * (A.A p i).val g := by
  have h := congrArg (fun x : A.U p => x.val g) ((A.A p).repr.symm_apply_apply d).symm
  simpa only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using h

private theorem vary_transfer {e a : A.ΔE} {f g : T.space}
    (hv : ∀ b ∈ (A.transfer a).support,
      A.invariant b g = if b.1 = e.1 then A.invariant b f else 0) :
    A.endoscopic a g = if a.1 = e.1 then A.endoscopic a f else 0 := by
  have h (i) (hi : i ∈ ((A.A a.1).repr (A.B a.1 a.2)).support) :
      (A.A a.1 i).val g = if a.1 = e.1 then (A.A a.1 i).val f else 0 := by
    apply hv ⟨a.1, i⟩
    rw [DistributionBasis.transfer, Finsupp.support_embDomain]
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  unfold DistributionBasis.endoscopic
  rw [evaluate _ g, evaluate _ f]
  split_ifs with hp
  · exact Finset.sum_congr rfl fun i hi => congrArg (_ * ·) ((h i hi).trans (ite_eq_left hp))
  · exact Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ((h i hi).trans (ite_eq_right hp))

/-- Isolation at a single part inside any specified class of tests admitting
ordinary variation there. The bounded set precedes the finite prescription. -/
theorem residualTests_meet (hl : T.LocallyFinite {p | C.residualCoordinates elliptic p ≠ 0})
    (e : A.ΔE) (Ω : Set T.space)
    (hv : ∀ f : T.space, ∃ X, T.Bounded X ∧ ∀ s : Finset A.Γ,
      ∃ g ∈ Ω, T.support g ⊆ X ∧ ∀ b ∈ s,
        A.invariant b g = if b.1 = e.1 then A.invariant b f else 0) :
    ∃ g ∈ Ω, g ∈ residualTests C e := by
  obtain ⟨p, j⟩ := e
  obtain ⟨f, hj, hother⟩ := separate_part C p j
  obtain ⟨X, hX, vary⟩ := hv f
  let s := (hl X hX).toFinset
  let t := insert (⟨p, j⟩ : A.ΔE) (s.sigma fun r => (C.residualCoordinates elliptic r).support)
  obtain ⟨g, hg, hgX, he⟩ := vary (t.biUnion fun a => (A.transfer a).support)
  have h (a : A.ΔE) (ha : a ∈ t) :
      A.endoscopic a g = if a.1 = p then A.endoscopic a f else 0 :=
    vary_transfer (e := ⟨p, j⟩) fun b hb => he b (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩)
  refine ⟨g, hg, (h ⟨p, j⟩ (Finset.mem_insert_self _ _)).trans ((ite_eq_left rfl).trans hj), ?_⟩
  rintro ⟨r, i⟩ hne
  by_contra hn
  have hc : C.residualCoordinates elliptic r i ≠ 0 := left_ne_zero_of_mul hn
  have hi : (A.B r i).val g ≠ 0 := right_ne_zero_of_mul hn
  have hr : r ∈ s := (hl X hX).mem_toFinset.mpr
    ⟨fun hz => hc (by rw [hz]; rfl), fun hd => hi ((localization A).1 r _ _ (hd.mono_left hgX))⟩
  have hm := Finsupp.mem_support_iff.mpr hc
  have heval := h ⟨r, i⟩ (Finset.mem_insert_of_mem (Finset.mem_sigma.mpr ⟨hr, hm⟩))
  apply hi
  by_cases hrp : r = p
  · subst r
    exact heval.trans ((ite_eq_left rfl).trans (hother i hm fun h => hne (congrArg (Sigma.mk p) h)))
  · exact heval.trans (ite_eq_right hrp)

end Separation

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE}
    {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {P : CentralPeriod χ S} {m : P.Volume} {V : LiftVolume m}

namespace CharacterReduction

variable (X : CharacterReduction M V D A) (W : M.Resolved)

theorem isolate (hv : A.LocalVariation elliptic) (ha : A.admissibleΔE e) :
    ∃ g ∈ T.adm, g ∈ residualTests (X.fixed W.b) e := by
  apply residualTests_meet _ ((W.supported ⟨_, X.tgt⟩).2 elliptic).2
  intro f
  obtain ⟨Y, hb, h⟩ := hv e.1 ((((localization A).2.2 X.weyl).2.1 e).mp ha) f
  refine ⟨Y, hb, fun s => ?_⟩
  obtain ⟨g, hg, hs, _, he⟩ := h s
  exact ⟨g, hg, hs, he⟩

theorem isolate_away (hv : VariesAway q A (liftable V D A)) (ha : A.admissibleΔE e)
    (hn : ¬ CentralΔE q A e) :
    ∃ g ∈ liftable V D A, g ∈ residualTests (X.fixed W.b) e := by
  have hn' : ∃ i, ¬ CentralΓ q A ⟨e.1, i⟩ := by
    by_contra! hc
    apply hn
    intro b hb
    rw [DistributionBasis.transfer, Finsupp.support_embDomain] at hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
    exact hc i
  apply residualTests_meet _ ((W.supported ⟨_, X.tgt⟩).2 elliptic).2
  intro f
  obtain ⟨Y, hb, h⟩ := hv e.1 ((((localization A).2.2 X.weyl).2.1 e).mp ha) hn' f
  refine ⟨Y, hb, fun s => ?_⟩
  obtain ⟨g, hg, hs, _, he⟩ := h s
  exact ⟨g, hg, hs, he⟩

end CharacterReduction

namespace CharacterReduction.Partition.Complement

variable {B : StableBase A e} {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {X : CharacterReduction M V D A} {Y : StableSum W (X.fixed W.b) B}
    {O : Y.PlainOrbits} {R : QuotientChoices Q} {g : T.space}
    {f : normOne q.globalKernel S → U.space} {L : O.Test V g} {N : X.Partition R f L}
    (H : N.Complement)

/-- With residual isolation every other grouped row integrates to zero,
even when the row itself does not vanish on translates. -/
theorem cancels_of_residualTests (hg : g ∈ residualTests (X.fixed W.b) e)
    (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (h : ∀ a, ¬ CentralΔE q A a.val →
      (H.rows a).orbits.Compares ∧ (H.rows a).data.QuotientFormula R) : N.Cancels := by
  have hi (a : ↥H.other) : m.Integrates (H.rows a).value 0 := by
    obtain ⟨hc, hd⟩ := h a (H.noncentral _ a.property)
    exact hg.2 a.val (H.different _ a.property) ▸ (H.rows a).integrates hsc hc hd
  have ht := Volume.Integrates.weighted (fun _ => 1) hi
  simp only [finsum_eq_sum_of_fintype, one_mul, Finset.sum_const_zero] at ht
  have hz : (∑ᶠ (a) (_ : a ≠ e), (X.fixed W.b).residualTerm elliptic g a) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    by_cases ha : a = e
    · simp [ha]
    · simp [hg.2 a ha]
  rw [Cancels, hz]
  exact ht.congr fun z => (H.upstairs z).symm

end CharacterReduction.Partition.Complement
end Langlands.Stabilization.Geometric.Descent
