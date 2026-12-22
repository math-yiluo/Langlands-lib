import Langlands.Stabilization.Geometric.Descent.JordanAverages

/-! # Component averages on descendant tests -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Stabilization.Geometric.Descent

section

variable {C : Type u} [Group C] [Finite C] {A : Type v}
    {V : Type w} [AddCommGroup V] [Module ℂ V]

/-- Average of a family of test vectors indexed by a finite group. -/
def componentMean (t : C → V) : V :=
  letI := Fintype.ofFinite C
  (Fintype.card C : ℂ)⁻¹ • ∑ c, t c

/-- Averaging the pullbacks and evaluating at a single label amounts to averaging
on the distinct labels in the orbit, regardless of the size of its stabilizer. -/
theorem eval_componentMean (ρ : C →* Equiv.Perm A) (a : A) (s : Finset A)
    (hs : ∀ b, b ∈ s ↔ ∃ c, ρ c a = b) (E : A → V →ₗ[ℂ] ℂ) (t : V) (u : C → V)
    (hu : ∀ c, E a (u c) = E (ρ c a) t) :
    E a (componentMean u) = ((s.card : ℂ)⁻¹ • ∑ b ∈ s, E b) t := by
  let _ := Fintype.ofFinite C
  have hmul (c d : C) (b : A) : ρ (c * d) b = ρ c (ρ d b) := by rw [map_mul]; rfl
  have hmem (c : C) (b : A) (hb : b ∈ s) : ρ c b ∈ s := by
    obtain ⟨d, rfl⟩ := (hs b).mp hb
    exact (hs _).mpr ⟨c * d, hmul _ _ _⟩
  have hrow (c : C) : (∑ b ∈ s, E (ρ c b) t) = ∑ b ∈ s, E b t := by
    refine Finset.sum_equiv (ρ c) (fun b => ⟨hmem c b, fun hb => ?_⟩) (fun _ _ => rfl)
    simpa only [← hmul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] using hmem c⁻¹ _ hb
  have hcol (b : A) (hb : b ∈ s) : (∑ c, E (ρ c b) t) = ∑ c, E (ρ c a) t := by
    obtain ⟨d, rfl⟩ := (hs b).mp hb
    exact Fintype.sum_equiv (Equiv.mulRight d) _ _ (fun c => (congrArg (fun i => E i t)
      (hmul c d a)).symm)
  have he : (s.card : ℂ) * (∑ c, E (ρ c a) t) = (Fintype.card C : ℂ) * (∑ b ∈ s, E b t) := by
    calc
      _ = ∑ b ∈ s, ∑ c, E (ρ c b) t := by
        rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs' : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
    ⟨ρ 1 a, (hs _).mpr ⟨1, rfl⟩⟩).ne'
  have hc : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [componentMean, map_smul, map_sum, hu, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_eq_mul]
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hc hs', mul_comm, he, mul_comm]

end

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {T : GeometricTests ζ S}
    {D : DistributionBasis ζ S T}

namespace LocalDescendant

variable (d : LocalDescendant q x k)

/-- Take any one lift and any pullback per rational component. -/
def RationalMean (t v : T.space) : Prop :=
  ∃ u : LocalRationalComponents x → T.space, v = componentMean u ∧
    ∀ c, ∃ g : localLifts q x, localLiftProjection q x g = c ∧ ConjugateTest (d.testValues T) g t (u c)

variable (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))

include h in
theorem exists_rationalMean (t : T.space) : ∃ v, d.RationalMean t v := by
  choose g hg using localLiftProjection_surjective q x
  choose u hu using fun c => h.tests (g c) t
  exact ⟨_, u, rfl, fun c => ⟨g c, hg c, hu c⟩⟩

theorem RationalMean.eval {t v : T.space} (hv : d.RationalMean t v) (a : ↥(D.ΓunipAt k)) :
    D.invariant a.val v = d.invariantAverage h a t := by
  obtain ⟨u, rfl, hu⟩ := hv
  apply eval_componentMean h.action a (d.invariantOrbit_finite h a).toFinset _
    (D.invariantUnipAt k) t u
  · intro c
    obtain ⟨g, rfl, hg⟩ := hu c
    rw [h.action_projection]
    exact (h.translate_apply g a hg).symm
  · intro b
    rw [Set.Finite.mem_toFinset, d.invariantOrbit_eq h]
    rfl

/-- Take a representative on the selected component modulo stably null tests,
then one automorphism and pullback per rational point of the component scheme. -/
def StableMean (D : DistributionBasis ζ S T) (t v : T.space) : Prop :=
  ∃ s : T.space, t - s ∈ D.stablyNull ∧ ∃ u : LocalStableComponents x → T.space,
    v = componentMean u ∧ ∀ c, ∃ g : d.stablePairs,
      d.stableProjection g = c ∧ StablePullback d g s (u c)

end LocalDescendant

namespace StableCompatible

variable {d : LocalDescendant q x k} (h : StableCompatible d D)
    (hs : Function.Surjective d.stableProjection)

include h hs in
theorem exists_stableMean (t : T.space) : ∃ v, d.StableMean D t v := by
  obtain ⟨s, hs', ht⟩ := h.represents t
  choose g hg using hs
  choose u hu using fun c => h.tests (g c) s hs'
  exact ⟨_, s, ht, u, rfl, fun c => ⟨g c, hg c, hu c⟩⟩

theorem stableMean_eval {t v : T.space} (hv : d.StableMean D t v) (a : ↥D.Δunip) :
    D.endoscopic a.val v = h.localAverage hs a t := by
  obtain ⟨s, ht, u, rfl, hu⟩ := hv
  apply eval_componentMean (h.action hs) a (h.localOrbit_finite hs a).toFinset _ D.stableUnip t u
  · intro c
    obtain ⟨g, rfl, hg⟩ := hu c
    rw [h.action_projection]
    exact (h.translate_apply g a hg).symm.trans (stableUnip_eq _ ht).symm
  · intro b
    rw [Set.Finite.mem_toFinset]
    rfl

end StableCompatible
end Langlands.Stabilization.Geometric.Descent
