import Langlands.Stabilization.Descent.UnitaryParameters
import Langlands.Stabilization.Descent.OrdinaryParametersProof
import Langlands.Stabilization.Descent.UnitaryTransportProof

/-! # The ordinary parameter and its linear action at the unitary identity -/

namespace Langlands.Stabilization.Descent.PrenormParameters

open scoped CategoryTheory.MonObj
open TwistedElliptic UnitaryOrbit

set_option autoImplicit false

/-- Evaluate the ordinary parameter in any frame through the prescribed endpoint. -/
theorem unitaryParameters : UnitaryParametersStatement := by
  intro C
  obtain ⟨⟨y, hy, hdy⟩, hσ⟩ := unitaryTransport.2 C
  refine ⟨⟨y, hy⟩, ?_⟩
  intro x hx
  have hxy : x = y := C.m_injective (hx.trans hy.symm)
  subst y
  refine ⟨hdy, fun hs => C.missed (C.q x) hs x rfl, ?_⟩
  intro A hq
  obtain ⟨_, _, unique, evaluate, _⟩ := ordinaryParameters C.hG A C.D
  refine ⟨unique (unitaryPoint C) x hq, ?_⟩
  intro p hp
  obtain ⟨hclass, haction, _⟩ := evaluate (unitaryPoint C) x p hp
  refine ⟨hclass, haction, ?_⟩
  intro σ
  constructor
  · rw [(haction σ).1]
    obtain ⟨s, hs, hsc⟩ := A.T.centralTwist_represents C.D A.geometric σ
    obtain ⟨t, ht, htc⟩ := hp.1
    change A.T.incl t = C.q x at ht
    exact ⟨s * t, by rw [map_mul, hs, ht], by rw [map_mul, hsc, htc]⟩
  · rw [map_mul, (hσ σ).2.1, hdy, smul_mul_assoc, one_mul]

end Langlands.Stabilization.Descent.PrenormParameters
