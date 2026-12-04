# The natural kernel identification of the local Fourier charts

Module `Langlands.Correspondence.Laumon.LocalFourierKernelIdentificationStatement`. It states one
proposition and proves nothing.

## Statement

`LocalFourierKernelIdentificationStatement` asserts, for every finite field `k`, prime `ℓ` with
`ringChar k ≠ ℓ`, additive character `ψ : k → ℚ̄_ℓ` and local Fourier phase `φ`, that the type
`LocalFourierKernelIdentification ℓ ψ φ` (module
`Langlands.Correspondence.Laumon.LocalFourierComparison`) is nonempty. An element is a natural
isomorphism of functors on arithmetic bounded constructible complexes `K` on `𝔸¹_k`, from

- the shifted global kernel `localFourierGlobalKernelFunctor ℓ ψ φ` (on objects
  `finiteFourierChartKernel ℓ ψ 0 K` for the phase `(∞,0')` and
  `infiniteFourierChartKernel ℓ ψ K` for the two others), followed by the derived pullback along
  the map of charts `localFourierGlobalChartMap k φ : T ×_k T' → ℙ¹_{X'} ×_{X'} T'`,

to

- the source restriction `localFourierSourceRestriction ℓ φ` (restriction to the origin trait
  `T` for the finite source; restriction to the punctured infinity trait `η` extended by zero
  for the infinite source), shifted by `[-1]`, followed by the local kernel construction
  `localFourierTraitKernel ℓ ψ φ` (pullback to `U_φ`, tensor product with the Artin–Schreier
  factor, extension by zero), shifted by `[2]`.

The statement asks for existence only; it does not prescribe the isomorphism.

## Origin

Laumon (1987), Lemme (2.4.2.1)(i)–(iii), printed p. 162, identifies the pullback along
`π × π'` of the vanishing cycles `RΦ(pr*(a, K) ⊗ 𝓛_ψ(xx')[1])` with the vanishing cycles of the
local kernel `pr*(V_!) ⊗ 𝓛_ψ(π/π')`, `𝓛_ψ(π'/π)` or `𝓛_ψ(1/ππ')`, shifted by `[2]`, for each of
the three choices of coordinates and every isomorphism `π*K ≅ V_![1]` (resp. `π*K ≅ V[1]` on
`η`); Laumon calls the lemma immediate. Its first step is the identification of the kernels
stated here. The
identification is the following computation. The preimage of `𝔸 × 𝔸'` in `T ×_k T'` is the
domain `U_φ` of the phase, so extension by zero commutes with pullback along the resulting open
square; the Fourier pairing `xx'` pulls back to `t/t'`, `t'/t` or `1/(tt')`; on `U_φ` the pullback
of `K` is the pullback of its source restriction, because `U_φ` lies over `η` when the source is
infinite; and the pullback and local kernel functors commute with the shifts. In the Library the
input carries the perverse shift through the representative and the global kernel the Fourier
shift `[1]`, which gives the shifts `[-1]` and `[2]` of the statement.

## Use

`LocalFourierChartComparisonStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierComparison`) asks for such an identification `bc`;
the comparison `localFourierChartComparison` is built from it through
`localFourierStrictKernelIso`.
