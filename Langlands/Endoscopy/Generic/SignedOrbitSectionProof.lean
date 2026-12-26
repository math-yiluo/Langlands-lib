import Langlands.Endoscopy.Generic.SignedOrbitSection
import Langlands.Endoscopy.Generic.SignedTraceProof
import Langlands.Endoscopy.Generic.SignedShiftProof
import Langlands.Endoscopy.Generic.IsometrySectionProof

/-! # Lifting conjugators for the signed twist -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter MulAction
open scoped _root_.Topology _root_.Matrix.Norms.Operator
universe h

/-- Cayley–Hamilton bound: a nilpotent square matrix vanishes at the power given
by its size. -/
private theorem nilpotent_pow_card {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι K} (h : IsNilpotent X) : X ^ Fintype.card ι = 0 := by
  have hc := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  simpa only [hc, map_pow, Polynomial.aeval_X] using X.aeval_self_charpoly

/-- Lift a map tending to the identity through a topological group embedding,
choosing a preimage where one exists and the identity elsewhere. -/
private theorem liftAtOne {H : Type h} [Group H] [TopologicalSpace H] [T2Space H]
    {G T : Type} [Group G] [TopologicalSpace G] [TopologicalSpace T]
    (ι : H →* G) (he : Topology.IsEmbedding ι) (b : T → G) (z : T)
    (hb : Tendsto b (𝓝 z) (𝓝 1)) :
    ∃ a : T → H, a z = 1 ∧ ContinuousAt a z ∧ ∀ v, (∃ j, ι j = b v) → ι (a v) = b v := by
  classical
  let a := fun v => if h : ∃ j, ι j = b v then h.choose else 1
  have ha : Tendsto a (𝓝 z) (𝓝 1) := by
    apply he.tendsto_nhds_iff.mpr
    rw [map_one]
    intro U hU
    change {v | ι (a v) ∈ U} ∈ 𝓝 z
    filter_upwards [show {v | b v ∈ U} ∈ 𝓝 z from hb hU] with v hv
    unfold a
    split
    · rename_i h
      rw [h.choose_spec]
      exact hv
    · rw [map_one]
      exact mem_of_mem_nhds hU
  have h1 : a z = 1 := tendsto_nhds_unique (tendsto_pure_nhds a z) (ha.mono_left (pure_le_nhds z))
  refine ⟨a,h1,by rwa [ContinuousAt,h1],?_⟩
  intro v hv
  exact (congrArg ι (dite_eq_left hv)).trans hv.choose_spec

/-- The orbit of the opposite shift in the skew Lie space of the signed fixed
group has a local section on the nilpotent cone, and no other nilpotent orbit
has the shift in its closure. -/
theorem signedOrbitSection : SignedOrbitSectionStatement.{h} := by
  intro F _ _ _ E _ _ _ _ _ T _ H _ _ _ _ σ hσ n ι i z he hfixed hi hi' hsk hact hz
  let N := Matrix (Fin (n+1)) (Fin (n+1)) E
  let _ : FiniteDimensional F N := FiniteDimensional.trans F E N
  obtain ⟨h1,hm,hinv,-,htw,-⟩ := signedTrace σ hσ (n+1)
  have hpow : ∀ k : ℕ, (i z) ^ k = 0 ↔ n+1 ≤ k := by
    rw [hz]
    exact (signedShift σ n).2.1
  have hnil := (hpow _).mpr le_rfl
  have hne := mt (hpow n).mp (Nat.not_succ_le_self _)
  have ho {v w : T} (hn : IsNilpotent (i v)) (hw : w ∈ orbit H v) : IsNilpotent (i w) := by
    obtain ⟨k,hk⟩ := hn
    obtain ⟨j,rfl⟩ := hw
    exact ⟨k,by rw [hact, Units.conj_pow, hk, mul_zero, zero_mul]⟩
  have hnil' : IsNilpotent (i z) := ⟨_, hnil⟩
  obtain ⟨b,hb,hb'⟩ := isometrySection (signedAdjoint σ (n+1)) (1 : Nˣ) n (i z)
    (signedAdjoint σ (n+1)).continuous_of_finiteDimensional h1 hm hinv (.inl h1)
    (by simp [hsk]) (by simp) hnil hne
  obtain ⟨a,ha1,hac,ha⟩ := liftAtOne ι he (b ∘ i) z (hb.comp (hi.tendsto z))
  have hsec : ∀ᶠ v in 𝓝 z, IsNilpotent (i v) → a v • z = v := by
    filter_upwards [(hi.tendsto z).eventually hb'] with v hv hn
    obtain ⟨hu,hc⟩ := hv (by simpa using nilpotent_pow_card hn) (by simp [hsk])
    have hfix : glTwist σ (n+1) hσ (b (i v)) = b (i v) := by
      rw [Units.val_one, mul_one, htw] at hu
      apply inv_injective
      apply Units.val_injective
      exact (b (i v)).mul_left_inj.mp (hu.trans (Units.inv_mul _).symm)
    have heq : ι (a v) = b (i v) := ha v ((hfixed _).mp hfix)
    apply hi'
    rw [hact, heq, ← hc, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨hnil',hne,⟨a,ha1,hac,hsec,hsec.mono fun _ h h' => h (ho hnil' h')⟩,?_⟩
  intro v hv hdis hcl
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp hcl _ hsec
  have hwz : w ∈ orbit H z := ⟨a w, hw (ho hv hw')⟩
  exact hdis (mem_orbit_trans (mem_orbit_symm.mp hw') hwz)

end Langlands.Endoscopy.Generic
