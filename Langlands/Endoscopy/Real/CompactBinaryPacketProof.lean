import Langlands.Endoscopy.Real.CompactBinaryPacketStatement
import Langlands.Endoscopy.Real.CompactBinaryChartProof
import Langlands.Endoscopy.Real.CompactBinaryCentralizerProof
import Langlands.Endoscopy.Real.RankOneFibreProof
import Langlands.Endoscopy.Real.EvenOuterPacketProof

/-! # The compact binary outer sums in rotation coordinates -/

open MeasureTheory Langlands.RealReductive

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Packet Multiplicative

universe u

namespace CompactBinary

set_option maxHeartbeats 600000 in
/-- The trivial line computes the two sums for every finite group mapping
onto the determinant quotient of the two distinct lines. -/
theorem IsRotation.comparison {d : ℝˣ} {r : ℝ} {e : Circle ≃ₜ* special 0 d}
    (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    {D : Type u} [Group D] [Finite D] (p : D →* Multiplicative (family.OEven even))
    (hp : Function.Surjective p) : HasComparison e p := by
  classical
  let α := realOuterAction 0 d binarySigns
  let ξ : special 0 d →ₜ* ℂˣ := 1
  have hq : ∀ g, ξ g ^ 2 = 1 := by simp [ξ]
  obtain ⟨hc, ht⟩ := rankOneFibre (A := Multiplicative (ZMod 2)) (by decide)
    α ξ hq (fun _ _ => rfl) determinant p hp
  refine ⟨hc, ?_⟩
  intro _ _ μ _ f hf s hs t z
  rw [correction_eq_one]
  let ν := μ.map (liftChart e)
  let val := ∫ x, f (twistedOrbit e t x) ∂μ
  obtain ⟨hint, horb⟩ := he.trace_integral μ hr t f hf
  have hξ : Integrable (fun g : domain d => f g * (ξ g : ℂ)) ν := by
    simpa [ξ] using hint
  have ha : (evenProjection family even (p s))⁻¹ = ofAdd 1 := by
    change (determinant (p s))⁻¹ = _
    rw [hs]
    decide
  obtain ⟨κ, _, hk⟩ := evenOuterPacket.{0,0,0,0,u,0,0} family even ⟨true, odd_one⟩
  have hη (k : (packet d).Occ) :
      ((packet d).pairing k).toMonoidHom.toHomUnits.comp κ.symm.toMonoidHom = 1 := by
    ext x
    change ((1 : AddChar (family.SOEven even) ℂ) (κ.symm x).toAdd) = 1
    simp
  obtain ⟨hu, heq⟩ := hk α (continuous_realOuterAction 0 d binarySigns _) p hp 1
    (packet d) (fun _ => fibre d p)
    (fun k => ⟨characterLine_irreducible ξ, characterLine_unitary ξ hq, by rw [hη]; exact hc⟩)
    (domain d) ν f s ha (fun _ => ⟨_, characterLine_trace ξ (domain d) ν f hξ⟩)
  have hv : HasRefinedCosetSum family even p 1 (packet d) (fun _ => fibre d p)
      (domain d) ν f s val := by
    refine ⟨Finset.univ, fun _ => val, ?_, ?_, ?_⟩
    · exact fun _ => ⟨fun _ => ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ => rfl⟩,
        fun _ => Finset.mem_univ _⟩
    · intro _ _
      let l : ComponentExtension determinant.toMonoidHom 1 := ⟨1, rfl⟩
      refine ⟨l, ?_⟩
      have hval : val = (1 : ℂ) * ∫ g : domain d, f g * (ξ g : ℂ) ∂ν := by
        simpa [ξ] using horb.symm
      rw [hval]
      exact ht (domain d) ν f hξ s 1 l
    · change val = ∑ _ : Unit, val
      simp
  have hz : HasRefinedCosetSum family even p 1 (packet d) (fun _ => fibre d p)
      (domain d) ν f s z ↔ z = val := ⟨fun h => hu.unique h hv, fun h => h.symm ▸ hv⟩
  exact ⟨hz, (heq z).symm.trans hz⟩

end CompactBinary

open CompactBinary

/-- The compact chart matches just the trivial character for stable sections.
Both outer packet sums have the twisted orbital integral as their unique value. -/
theorem compactBinaryPacket : CompactBinaryPacketStatement.{u} := by
  intro d hd a ha
  have hr : Real.sqrt (-d.val) ^ 2 = -d.val := Real.sq_sqrt (neg_nonneg.mpr hd.le)
  obtain ⟨e, he, _⟩ := compactBinaryChart d _ hr
  refine ⟨e, he, ?_, fun p hp => he.comparison hr p hp⟩
  intro φ hs
  have hj := nonsplit_sign hd a ha
  have hp := (compactBinaryCentralizer.quotient hj φ hs).1
  let _ := parameter_finite compactBinaryCentralizer hj φ hs
  refine ⟨?_, hp, he.comparison hr _ hp⟩
  intro u ξ
  have hm := (stable_iff_matches_one hj φ e u).mp hs
  exact ⟨fun h => h.unique hm, fun h => h.symm ▸ hm⟩

end Langlands.Endoscopy.Real
