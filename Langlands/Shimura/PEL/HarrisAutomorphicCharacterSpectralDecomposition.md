# Discrete decomposition of Harris automorphic forms of a positive real character

The theorem `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.harrisAutomorphicCharacterSpectralDecomposition`
proves `HarrisAutomorphicCharacterSpectralDecompositionStatement D C`. For a division algebra
datum \(D\) with Harris signature charts \(C\), the space \(\mathcal A_{\chi_0}\) is the
internal direct sum of the images of the maps
\(\Psi_t : (P_t)_{K_\infty}\otimes_{\mathbb C} U_t \to \mathcal A_{\chi_0}\).
The maps are injective and intertwine the Harris compact, complex Lie algebra, and
finite adelic actions. The real representations have central characters and are unitary
on the norm-one group. The finite adelic representations are admissible and irreducible.
[Statement and references](HarrisCMAutomorphicMatsushimaHeckeInputs.md#discrete-decomposition-of-the-automorphic-forms)

The zero space gives the empty direct sum. Otherwise
`exists_positiveRealCpow_of_ne_bot` gives \(s\in\mathbb C\) with \(\chi_0(r)=r^s\).
Multiplication by the adelic character \(\eta_s=|\nu|_{\mathbb A}^{s/2}\) gives the
linear equivalence \(\Theta:\mathcal A_1\simeq\mathcal A_{\chi_0}\) of
`multiplierCpowCharacterTwist`. This is the change of central character described
by Borel–Jacquet in *Automorphic forms and automorphic representations*, §2.2.

The affine linear embedding theorem supplies a faithful matrix representation of the
rational similitude group. Its rank is positive because the scalar point \(2\) and
the identity have different multipliers. The maximal compact used in
`exists_maximalCompact_infiniteRealMaximalCompact` contains the multiplier-one part of
the Harris stabilizer at infinity. This construction applies to all of the signature
charts in the statement.

`exists_cuspidalDecomposition` writes \(\mathcal A_1\) as the internal sum of the
pullbacks \(M_t=\Phi_1^{-1}(V_t)\) of the irreducible \(L^2\) occurrences along
`cuspidalL2Map`. For each \(t\), `exists_cuspidalTensorFactorization` gives the
archimedean module \(W_t\), the finite adelic representation \(\tau_t\) on \(U_t\), and
an injective intertwiner \(\Xi_t:W_t\otimes U_t\to\mathcal A_1\) with image \(M_t\).
These results implement the use of the cuspidal discrete spectrum described in
Borel–Jacquet §4.6.

`cuspidalRealRepresentation` gives \(P_t\) on the closure of \(\Phi_1(W_t)\) with
the real action twisted by \(\eta_{s,\infty}\). Its finite-vector map gives a linear
equivalence \(e_t:W_t\simeq(P_t)_{K_\infty}\). The norm-one unitarity and the central
character come from `inner_cuspidalRealAction_normOne` and
`exists_centralCharacter_cuspidalRealAction`. The open kernel of \(\eta_{s,f}\)
allows `isAdmissible_twist_iff` to transfer admissibility to the twist of \(\tau_t\),
and `isIrreducible_twist_iff` transfers irreducibility.

The proof sets \(\Psi_t=\Theta\circ\Xi_t\circ(e_t^{-1}\otimes 1)\). For a Harris
compact element, `exists_cuspidalKAction_eq` gives an element of the chosen compact
acting the same way on \(\mathcal A_1\). The action on both sides of \(\Psi_t\)
acquires the real character factor at that Harris element. The Lie actions on
both sides acquire the scalar term `multiplierCpowLieCharacter C s`, and the
finite adelic actions acquire the factor \(\eta_{s,f}\). The three intertwining
identities follow by evaluating on pure tensors. Since \(e_t\) and \(\Theta\) are
linear equivalences, \(\Psi_t\) is injective and has image \(\Theta(M_t)\).
The map \(\Theta\) preserves independence and carries the supremum of the \(M_t\)
to the whole of \(\mathcal A_{\chi_0}\), giving the asserted internal direct sum.
