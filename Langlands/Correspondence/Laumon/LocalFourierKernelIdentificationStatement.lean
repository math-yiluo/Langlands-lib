import Langlands.Correspondence.Laumon.LocalFourierComparison

/-!
# The natural kernel identification of the local Fourier charts

For a local Fourier phase `φ`, the pullback along the map of charts
`localFourierGlobalChartMap k φ : T ×_k T' → ℙ¹_{X'} ×_{X'} T'` of the shifted global kernel
`B̄_K[1]` is identified, naturally in the input `K`, with the local kernel of the source
restriction `R(K)[-1]`, shifted by `[2]` (`LocalFourierKernelIdentification`). This module states
that such an identification exists. It is the identification of kernels in Laumon's Lemme
(2.4.2.1), printed p. 162: the preimage of `𝔸 × 𝔸'` in `T ×_k T'` is the domain `U_φ` of the
phase, extension by zero commutes with pullback along the resulting open square, the Fourier
pairing pulls back to `t/t'`, `t'/t` or `1/(tt')`, and for an infinite source `U_φ` lies over the
generic point `η` of the source trait.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- For every finite field `k`, prime `ℓ ≠ char k`, additive character `ψ` and local Fourier phase
`φ`, there is a natural identification of the pullback along the map of charts of the shifted
global kernel with the local kernel of the shifted source restriction, shifted by `[2]`
(Laumon 1987, Lemme (2.4.2.1), printed p. 162). -/
def LocalFourierKernelIdentificationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase),
    Nonempty (LocalFourierKernelIdentification ℓ ψ φ)

end Langlands.Henniart.Laumon
