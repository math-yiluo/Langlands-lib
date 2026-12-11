import Langlands.BaseChange.Unitary.SimilitudeAdjointEntries
import Langlands.BaseChange.Unitary.SimilitudeMultiplierImage
import Langlands.Shimura.Unitary.AntidiagonalCartan

/-! # The adjoint at a fixed coefficient index -/

open Langlands.Shimura

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- At a fixed index the adjoint is the antidiagonal adjoint for the fixed automorphism. -/
theorem adjoint_fixed (A : C.unitary.R) {w : C.unitary.W} (hw : C.unitary.bar w = w) :
    C.adjoint A w =
      AntidiagonalCartan.adjoint Fin.revPerm (C.unitary.fixedConj w hw).toRingHom (A w) := by
  ext i j
  have he := ringEquiv_cast_pi_apply (R := C.unitary.B) (fun z => A z j.rev i.rev) hw.symm
  rw [C.adjoint_entry, AntidiagonalCartan.adjoint_apply]
  change _ = C.unitary.c w (RingEquiv.cast hw.symm (A w j.rev i.rev))
  exact congrArg (C.unitary.c w) he.symm

end Langlands.BaseChange.Unitary.SimilitudeModel
