import Langlands.Global.AdelicImaginaryIntertwiningExistence
import Langlands.Global.LocalWavePacketMainTermFamilyProof
import Langlands.Global.AdelicInducedRestrictionMemLp

/-! # The operators `M(w, λ) : H_P → H_{P'}` on the imaginary axis

`imaginaryIntertwiningExistence` proves `ImaginaryIntertwiningExistenceStatement` (Arthur 2005,
Theorem 7.2(a), on the imaginary axis). It applies the bridge
`imaginaryIntertwiningExistenceBridge` to its two premises: the unitarity of the intertwining
operators on `A^2_P` at imaginary parameters (`MainTermFamily.intertwiningImaginaryUnitarity`) and
the square integrability of the restrictions of elements of `A^2_P`
(`inducedRestrictionMemLp`). -/

namespace Langlands.Global

/-- **Existence of the operators `M(w, λ) : H_P → H_{P'}` on the imaginary axis** (Arthur 2005,
Theorem 7.2(a); Mœglin–Waldspurger IV.1.11 (b), VI.2.1 (i)). The bridge
`imaginaryIntertwiningExistenceBridge` applied to `MainTermFamily.intertwiningImaginaryUnitarity`
and `inducedRestrictionMemLp`. -/
theorem imaginaryIntertwiningExistence : ImaginaryIntertwiningExistenceStatement :=
  imaginaryIntertwiningExistenceBridge MainTermFamily.intertwiningImaginaryUnitarity
    inducedRestrictionMemLp

end Langlands.Global
