import Langlands.Stabilization.Geometric.Descent.StablePeriodIsolation
import Langlands.Stabilization.Geometric.OrbitalSeparation
import Langlands.Stabilization.Geometric.TransferRowsProof

/-! # Simultaneous isolation of the projected rows and the residual expansion -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod GeometricRange TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {M : CoefficientSystem.{0,0,0,0} F}

section Separation

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ S}
    {A : DistributionBasis ζ S T} (C : CoefficientFamilies.{0,0,0,0} A)

/-- The second support concerns the projected plain expansion before its
 coefficients have been identified with fixed-character coefficients. -/
def projectedTests (e : A.ΔE) (E : Set A.ΔE) : Set T.space :=
  {g ∈ residualTests C e | ∀ a ∈ E, a ≠ e → A.endoscopic a g = 0}

private theorem separate (E : Set A.ΔE) (hE : T.DiscreteIndices E) (p : ζ.Part S)
    (j : A.delta p) : ∃ f : T.space, (A.B p j).val f = 1 ∧ ∀ i,
      ((⟨p, i⟩ : A.ΔE) ∈ E ∨ i ∈ (C.residualCoordinates elliptic p).support) →
        i ≠ j → (A.B p i).val f = 0 := by
  let v : A.delta p → Module.Dual ℂ T.space := fun i => (A.B p i).val
  have hv : LinearIndependent ℂ v :=
    (A.B p).linearIndependent.map' (A.U p).subtype (Submodule.ker_subtype _)
  obtain ⟨t, ht⟩ : ∃ t, v j t ≠ 0 := by
    by_contra! he
    exact hv.ne_zero j (LinearMap.ext he)
  have hm : ¬ Disjoint (T.support t) (ζ.locus S p) := fun h => ht ((localization A).1 p _ t h)
  have hs : ((Function.Embedding.sigmaMk p) ⁻¹' E).Finite := by
    have ht' := hE (T.support t) ⟨{t}, by simp⟩
    exact (ht'.preimage_embedding (Function.Embedding.sigmaMk p)).subset fun _ hi => ⟨hi, hm⟩
  let s := (hs.toFinset ∪ (C.residualCoordinates elliptic p).support).erase j
  let U := Submodule.span ℂ (v '' ↑s)
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image v)
  have hn : v j ∉ U := hv.notMem_span_image (by simp [s])
  have hd : v j ∉ U.dualCoannihilator.dualAnnihilator := by
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  rw [Submodule.mem_dualAnnihilator] at hd
  push Not at hd
  obtain ⟨f, hf, hne⟩ := hd
  refine ⟨(v j f)⁻¹ • f, (map_smul (v j) _ _).trans (inv_mul_cancel₀ hne), fun i hi hij => ?_⟩
  have his : i ∈ s := Finset.mem_erase.mpr ⟨hij, Finset.mem_union.mpr
    (hi.imp_left fun he => hs.mem_toFinset.mpr he)⟩
  have hz := (Submodule.mem_dualCoannihilator f).mp hf (v i)
    (Submodule.subset_span (Set.mem_image_of_mem v his))
  exact (map_smul (v i) _ _).trans (by rw [hz, smul_zero])

variable {C}

theorem projectedTests_meet (hl : T.LocallyFinite {p | C.residualCoordinates elliptic p ≠ 0})
    (E : Set A.ΔE) (hE : T.DiscreteIndices E) (e : A.ΔE) (Ω : Set T.space)
    (hv : ∀ f : T.space, ∃ X, T.Bounded X ∧ ∀ s : Finset A.Γ,
      ∃ g ∈ Ω, T.support g ⊆ X ∧ ∀ b ∈ s,
        A.invariant b g = if b.1 = e.1 then A.invariant b f else 0) :
    ∃ g ∈ Ω, g ∈ projectedTests C e E := by
  obtain ⟨p, j⟩ := e
  obtain ⟨f, hj, hother⟩ := separate C E hE p j
  obtain ⟨X, hX, vary⟩ := hv f
  let s := (hl X hX).toFinset.sigma fun r => (C.residualCoordinates elliptic r).support
  let t := insert (⟨p, j⟩ : A.ΔE) ((hE X hX).toFinset ∪ s)
  obtain ⟨g, hg, hgX, he⟩ := vary (t.biUnion fun a => (A.transfer a).support)
  have h (a : A.ΔE) (ha : a ∈ t) :
      A.endoscopic a g = if a.1 = p then A.endoscopic a f else 0 := by
    rw [(transferRows A).2.2.1 a g, (transferRows A).2.2.1 a f]
    have hb (b) (hba : b ∈ (A.transfer a).support) := he b (Finset.mem_biUnion.mpr ⟨a, ha, hba⟩)
    by_cases hp : a.1 = p
    · rw [ite_eq_left hp]
      exact Finset.sum_congr rfl fun b hba => congrArg (_ * ·) ((hb b hba).trans
        (ite_eq_left (((transferRows A).1 a b hba).trans hp)))
    · rw [ite_eq_right hp]
      exact Finset.sum_eq_zero fun b hba => mul_eq_zero_of_right _ ((hb b hba).trans
        (ite_eq_right (fun hbp => hp (((transferRows A).1 a b hba).symm.trans hbp))))
  have hz (a : A.ΔE) (ha : a ≠ ⟨p, j⟩)
      (hm : a ∈ E ∨ a.2 ∈ (C.residualCoordinates elliptic a.1).support) : A.endoscopic a g = 0 := by
    by_contra hn
    have hx : ¬ Disjoint X (ζ.locus S a.1) :=
      fun hd => hn ((localization A).1 _ (A.B _ _) _ (hd.mono_left hgX))
    have hat : a ∈ t := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union.mpr
      rcases hm with h1 | h2
      · exact Or.inl ((hE X hX).mem_toFinset.mpr ⟨h1, hx⟩)
      · have hc := Finsupp.mem_support_iff.mp h2
        exact Or.inr (Finset.mem_sigma.mpr ⟨(hl X hX).mem_toFinset.mpr
          ⟨fun h0 => hc (by rw [h0]; rfl), hx⟩, h2⟩)
    apply hn
    rw [h a hat]
    obtain ⟨r, i⟩ := a
    by_cases hr : r = p
    · subst r
      exact (ite_eq_left rfl).trans (hother i hm fun hij => ha (congrArg (Sigma.mk p) hij))
    · exact ite_eq_right hr
  refine ⟨g, hg, ⟨(h ⟨p, j⟩ (Finset.mem_insert_self _ _)).trans ((ite_eq_left rfl).trans hj),
    fun a ha => ?_⟩, fun a hm ha => hz a ha (.inl hm)⟩
  unfold CoefficientFamilies.residualTerm
  by_cases hc : C.residualCoordinates elliptic a.1 a.2 = 0
  · exact mul_eq_zero_of_left hc _
  · exact mul_eq_zero_of_right _ (hz a ha (.inr (Finsupp.mem_support_iff.mpr hc)))

end Separation

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE}
    {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {P : CentralPeriod χ S} {m : P.Volume} {V : LiftVolume m}

namespace CharacterReduction

variable (X : CharacterReduction M V D A) (W : M.Resolved)

theorem isolate_projected (hv : A.LocalVariation elliptic) (ha : A.admissibleΔE e)
    (E : Set A.ΔE) (hE : T.DiscreteIndices E) :
    ∃ g ∈ T.adm, g ∈ projectedTests (X.fixed W.b) e E := by
  apply projectedTests_meet ((W.supported ⟨_, X.tgt⟩).2 elliptic).2 E hE
  intro f
  obtain ⟨Y, hb, h⟩ := hv e.1 ((((localization A).2.2 X.weyl).2.1 e).mp ha) f
  refine ⟨Y, hb, fun s => ?_⟩
  obtain ⟨g, hg, hs, _, he⟩ := h s
  exact ⟨g, hg, hs, he⟩

theorem isolate_projected_away (hv : VariesAway q A (liftable V D A)) (ha : A.admissibleΔE e)
    (hn : ¬ CentralΔE q A e) (E : Set A.ΔE) (hE : T.DiscreteIndices E) :
    ∃ g ∈ liftable V D A, g ∈ projectedTests (X.fixed W.b) e E := by
  have hn' : ∃ i, ¬ CentralΓ q A ⟨e.1, i⟩ := by
    by_contra! hc
    apply hn
    intro b hb
    rw [DistributionBasis.transfer, Finsupp.support_embDomain] at hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
    exact hc i
  apply projectedTests_meet ((W.supported ⟨_, X.tgt⟩).2 elliptic).2 E hE
  intro f
  obtain ⟨Y, hb, h⟩ := hv e.1 ((((localization A).2.2 X.weyl).2.1 e).mp ha) hn' f
  refine ⟨Y, hb, fun s => ?_⟩
  obtain ⟨g, hg, hs, _, he⟩ := h s
  exact ⟨g, hg, hs, he⟩

end CharacterReduction
end Langlands.Stabilization.Geometric.Descent
