import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferAssembly
import Langlands.Stabilization.Elliptic.SL2.StrongIndexProof

/-! # Transfer of the regular elliptic pairs of `SL₂` from the torus triples -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer.SL2

open _root_.Langlands.Stabilization.Elliptic.SL2
  hiding NeutralTransfer TorusTransfer TransferIndex TransferStatement

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Coefficient GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data

set_option autoImplicit false

/-- The existence of a triple, up to equivalence, carrying the torus transfer for every
quadratic extension. -/
def TorusTriplesStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
    (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F)),
    (∀ t, (e t).geometric = I.cl t) →
    ∀ (L : MatrixLGroup Gal(AlgebraicClosure F/F)) (M : DualModel F (group F) L)
      (E : Quadratics F), ∃ A : GaloisEllipticTriple F L, ∀ B : GaloisEllipticTriple F L,
        A.Equivalent B → Nonempty (TorusTransfer I e M B E)

/-- The transfer statement for `SL₂` follows from the regular transfer, the correspondence of
endoscopic pairs, the regular coefficients and the torus triples. -/
theorem transfer_of (hT : RegularTransferStatement)
    (hC : EndoscopicPairCorrespondenceStatement) (hK : RegularCoefficientStatement)
    (hTor : TorusTriplesStatement) : TransferStatement :=
  fun F _ _ p I e he L M R =>
    ⟨nonempty_transferIndex_of strongIndex hT hC I e he M R (hTor F p I e he L M),
      coefficients_of hK hC strongIndex F p I e he L M R⟩

end Langlands.Stabilization.Elliptic.GaloisTransfer.SL2
