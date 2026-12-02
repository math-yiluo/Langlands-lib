# Transfer of the Frobenius sequence along exact functors

Module `Langlands.CategoryTheory.IsoAlgebraFrobeniusSequenceTransfer`, namespace
`Langlands.IsoAlgebra`. It builds on `Langlands.CategoryTheory.IsoAlgebraFrobeniusSequence`, whose
Markdown introduces the setting: an adjunction `adj : L ⊣ R` between abelian categories \(C\)
and \(D\), an autoequivalence \(T\) of \(D\), an isomorphism `e : L ⋙ T ≅ L`, the adjunction
`ofCompIsoAdjunction e adj`, and the property `frobeniusSequence e adj`.

## The Frobenius sequence as a short complex

- `frobAut e adj N`: the Frobenius automorphism
  \(\psi_N = \) `transportAut e adj (ofCompIso e N)` of \(R L N\), as an endomorphism of
  `R.obj (L.obj N)`. `transportAutSubIdEpi_iff` says that
  `TransportAutSubIdEpi e adj (ofCompIso e N)` holds if and only if \(\psi_N - 1\) is an
  epimorphism.
- `invι e adj N`: the inclusion into \(R L N\) of the invariants
  `(ofCompIso e ⋙ ofCompIsoRightAdjoint e adj).obj N` of \(\psi_N\). It is a monomorphism, and
  `isLimitInvι` says that it is a kernel of \(\psi_N - 1\). The equalizer of \(\psi_N\) and the
  identity is a kernel of the difference (Mathlib's `Preadditive.isLimitKernelForkOfFork`).
- `ofCompIsoAdjunction_unit_app_invι`: the unit \(N \to\) `(ofCompIsoRightAdjoint e adj).obj
  (ofCompIso e N)` of `ofCompIsoAdjunction e adj`, followed by `invι e adj N`, is the unit
  \(\eta_N : N \to R L N\) of `adj`. *Proof.* Unfold `ofCompIsoAdjunction`, which is the
  composite of `trivialInvariantsAdjunction` with the lifted adjunction
  `IsoAlgebra.mapOfNatIsoAdjunction`, transported along `ofCompIsoIso`. The unit of the lifted
  adjunction has underlying morphism \(\eta_N\), and the unit of `trivialInvariantsAdjunction`
  followed by the inclusion of the invariants is the identity.
- `unit_app_comp_frobAut_sub_id`: \(\eta_N \circ (\psi_N - 1) = 0\) (composition in diagram
  order), so `frobeniusShortComplex e adj N` is the short complex
  \(N \xrightarrow{\eta_N} R L N \xrightarrow{\psi_N - 1} R L N\).
- `unitIsoLocus_ofCompIsoAdjunction_iff`: the unit of `ofCompIsoAdjunction e adj` is an
  isomorphism at \(N\) (`Langlands.Adjunction.unitIsoLocus`) if and only if
  `frobeniusShortComplex e adj N` is exact and \(\eta_N\) is a monomorphism. *Proof.* By
  Mathlib's `ShortComplex.exact_and_mono_f_iff_f_is_kernel`, the right side says that
  \(\eta_N\) is a kernel of \(\psi_N - 1\). Then \(\eta_N\) factors as the unit followed by the
  kernel `invι e adj N`. If the unit is invertible, \(\eta_N\) is a kernel. Conversely, if
  \(\eta_N\) is a kernel, the comparison isomorphism between the two kernels composes with
  `invι e adj N` to \(\eta_N\), so it is the unit, since `invι e adj N` is a monomorphism.

## Transfer of acyclicity

- `rightAcyclic_map_of_iso`. Let \(R : D \to C\) and \(R' : D' \to C'\) be additive left exact
  functors, with \(D\) and \(D'\) having injective resolutions. Let \(\Phi : C' \to C\) be additive
  and right exact, and \(\Psi : D' \to D\) additive and exact. Let
  \(\beta : R \circ \Psi \cong \Phi \circ R'\), written `Ψ ⋙ R ≅ R' ⋙ Φ` in Lean.
  Assume \(\Psi\) sends injective objects to
  \(R\)-acyclic objects. Then \(\Psi\) sends \(R'\)-acyclic objects to \(R\)-acyclic objects.

  *Proof.* By induction on \(q\), show that \(R^{q+1} R (\Psi Y) = 0\) for all \(R'\)-acyclic
  \(Y\). Embed \(Y\) into an injective \(I\) with cokernel \(Q\). Then \(Q\) is \(R'\)-acyclic
  (weil-conjectures' `ShortExact.rightAcyclic_X₃`), and \(0 \to \Psi Y \to \Psi I \to \Psi Q \to 0\)
  is short exact. Use the long exact sequence of the \(R^q R\)
  (weil-conjectures' `ShortExact.exists_rightDerived_δ_exact`). For \(q = 0\), the map
  \(R \Psi I \to R \Psi Q\) is identified by \(\beta\) with \(\Phi\) of \(R' I \to R' Q\). That
  map is an epimorphism because \(Y\) is \(R'\)-acyclic (`ShortExact.map_of_rightAcyclic`), and
  \(\Phi\) preserves epimorphisms. So the connecting morphism into \(R^1 R (\Psi Y)\) vanishes.
  The map \(R^1 R(\Psi Y) \to R^1 R(\Psi I) = 0\) vanishes too. For \(q + 1\), the term before
  \(R^{q+2} R(\Psi Y)\) is \(R^{q+1} R(\Psi Q) = 0\) by induction, and the term after is
  \(R^{q+2} R(\Psi I) = 0\). This is the argument of weil-conjectures'
  `Functor.rightAcyclic_of_epi_map_g`.

## Transfer of the Frobenius sequence

- `frobeniusSequence_map_of_iso`. Take a second datum `adj' : L' ⊣ R'`, `T'`, `e'` on abelian
  categories \(C'\) and \(D'\), and an additive exact functor \(\Phi : C' \to C\). Fix \(N\) in
  \(C'\) and an isomorphism \(\theta : R L (\Phi N) \cong \Phi (R' L' N)\) satisfying two
  conditions:
  - \(\theta\) carries \(\eta_{\Phi N}\) to \(\Phi(\eta'_N)\): \(\eta_{\Phi N} \circ \theta =
    \Phi(\eta'_N)\) in diagram order;
  - \(\theta\) intertwines \(\psi_{\Phi N}\) and \(\Phi(\psi'_N)\).

  Suppose also that \(L(\Phi N)\) is \(R\)-acyclic whenever \(L' N\) is \(R'\)-acyclic. Then
  `frobeniusSequence e' adj' N` implies `frobeniusSequence e adj (Φ.obj N)`.

  *Proof.* \(\psi_{\Phi N} - 1\) is the conjugate by \(\theta\) of \(\Phi(\psi'_N - 1)\), an
  epimorphism since \(\Phi\) is right exact. The short complex
  `frobeniusShortComplex e adj (Φ.obj N)` is isomorphic, through the identity and \(\theta\), to
  the image under \(\Phi\) of `frobeniusShortComplex e' adj' N`. The latter is exact because
  \(\Phi\) is exact. Also \(\eta_{\Phi N} = \Phi(\eta'_N) \circ \theta^{-1}\) is a monomorphism.
  Conclude by `unitIsoLocus_ofCompIsoAdjunction_iff`.

## Use

In the intended geometric application, \(L = p^*\) and \(R = p_*\) for the projection \(p\) of a
geometric fibre. There \(\Phi\) is the pushforward of module objects along a closed immersion, and
\(\Psi\) is the pushforward along its base change to the geometric fibres. This module states and
proves only the categorical transfer.

## Provenance

Standard homological algebra: kernels and exactness under exact functors, the long exact sequence
of right derived functors, and dimension shifting. The dimension-shifting argument follows the
proof of weil-conjectures' `Functor.rightAcyclic_of_epi_map_g`
(`WeilConjectures/CategoryTheory/Abelian/RightDerived/Acyclic.lean`, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`).
