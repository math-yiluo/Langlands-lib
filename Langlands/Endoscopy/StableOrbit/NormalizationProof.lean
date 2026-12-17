import Langlands.Endoscopy.StableOrbit.Normalization
import Langlands.Analysis.Local.QuotientConjugateProof
import Mathlib.Tactic.Group

/-! # Changing representatives with a common centralizer measure -/

namespace Langlands.Endoscopy.StableOrbit

open TwistedConjugacy MeasureTheory QuotientIntegration MulAction

universe u v w t

private theorem conjugation_identity {G : Type v} [Group G] (g k r a : G)
    (hc : a * (k⁻¹ * (r * g)) = k⁻¹ * (r * g) * a) :
    k * a * k⁻¹ = r * (g * a * g⁻¹) * r⁻¹ := by
  calc
    _ = k * (a * (k⁻¹ * (r * g))) * (r * g)⁻¹ := by group
    _ = _ := by rw [hc]; group

/-- A common centralizer measure gives transport for every rational class. -/
theorem orbitalTransport : OrbitalTransportStatement.{u,v,w,t} := by
  intro Γ G X _ _ _ _ _ x _ _ _ _ _ T _ _ _ _ _ ι hcentral dg _ dt _ _ A B hA hB c
  let g := (A.repr c).val
  let k := (B.repr c).val
  let H := stabilizer (fixedGroup Γ G) (g • x.val)
  let J := stabilizer (fixedGroup Γ G) (k • x.val)
  let := A.measurableSpace c
  let := B.measurableSpace c
  obtain ⟨r, hr⟩ := Quotient.exact ((B.class_repr c).trans (A.class_repr c).symm)
  change r.val • (g • x.val) = k • x.val at hr
  refine ⟨r, hr, ?_⟩
  have hz : k⁻¹ * (r.val * g) ∈ isotropy G x := by
    change (k⁻¹ * (r.val * g)) • x.val = x.val
    rw [mul_smul, mul_smul, hr, inv_smul_smul]
  obtain ⟨_, hqA, eA, heA, hmA⟩ := hA c
  obtain ⟨hJ, hqB, eB, heB, hmB⟩ := hB c
  let e : H ≃ₜ* J := eA.symm.trans eB
  have hea (a : T) : e (eA a) = eB a := by
    change eB (eA.symm (eA a)) = eB a
    rw [eA.symm_apply_apply]
  have he (b : H) : (e b).val = r * b.val * r⁻¹ := by
    obtain ⟨a, rfl⟩ := eA.surjective b
    rw [hea]
    apply Subtype.ext
    change (eB a).val.val = r.val * (eA a).val.val * r.val⁻¹
    rw [heB, heA]
    exact conjugation_identity g k r.val (ι a).val
      (congrArg Subtype.val (hcentral a ⟨_, hz⟩).eq)
  have hdt : MeasurePreserving e (Measure.map eA dt) (Measure.map eB dt) := by
    refine ⟨e.continuous.measurable, ?_⟩
    have me : Measurable (⇑e) := e.continuous.measurable
    have ma : Measurable (⇑eA) := eA.continuous.measurable
    rw [Measure.map_map me ma, show e ∘ eA = ⇑eB from funext hea]
  have := isMulRightInvariant_map eA dt
  have := isMulRightInvariant_map eB dt
  obtain ⟨q, hq, _, hp⟩ := conjugateMeasure _ H J hJ r e he dg
    (Measure.map eA dt) (Measure.map eB dt) hdt (A.measure c) hmA
  exact ⟨q.toMeasurableEquiv, hq, hp (B.measure c) hmB⟩

end Langlands.Endoscopy.StableOrbit
