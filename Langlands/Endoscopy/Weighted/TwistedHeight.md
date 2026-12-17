# The height on a twisted chamber

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.3,
p. 123, defines the height by the absolute values of invariant rational
characters and extends it by \(H_{\widetilde P}(umk)=H_{\widetilde M}(m)\).
`TwistedHeightData.height` implements this extension on rational points
over a nonarchimedean local field \(F\).

## Coordinates and integral data

`TwistedHeightData` uses reductive integral models of \(G\) and \(M\),
a twisted space for \(G(F)\), a twisted unit, and an injective homomorphism
\(j:M(F)\to G(F)\). The ambient integral points give \(K\), and
\(j^{-1}K\) is the integral subgroup for \(M\). The automorphism \(\theta\)
of \(M(F)\) intertwines with conjugation by the origin of the twisted
unit. `fixedCharacters` uses the rational characters of the group
scheme \(M\) whose evaluations on \(M(F)\) are invariant under \(\theta\).

Use a real inner product space and a subspace \(a\) intended to realize
\(\mathfrak a_{\widetilde M}\). The linear map `project` takes a real
additive functional on rational characters to \(a\). The forms `pair`
on \(a\) indexed by the fixed characters separate points and evaluate
`project` by restriction to those characters. Thus `leviHeight` applies
`project` to the logarithm in `Langlands.Endoscopy.localHeight`, with
the absolute value normalized by the residue cardinality.

The chambers are indexed by `GMFamily.parabolics R a`. For each \(P\),
the supplied subgroup \(N_P\) is normalized by \(j(M(F))\). We require
\(G(F)=N_P j(M(F)) K\) and that \(u j(m)\in K\), \(u\in N_P\), implies
integrality of \(m\). In the application these are the unipotent radicals,
Iwasawa decompositions and integral Levi projections in good position.
The definition isolates these hypotheses. Establishing the parabolic
realization, the positivity of the negative heights and the full
unramified pinning conditions is separate.

## Independence and transformation

For affine \(M\), `leviHeight_integral` uses compactness of the integral
points and `Plancherel.compactSubgroup_le_rationalCommonNormKernel`.
Their rational norm logarithm vanishes. The linear projection therefore
vanishes too. For \(u j(m) k=u' j(n) k'\) we have
\[
  (j(m)^{-1}u^{-1}u'j(m))j(m^{-1}n)=k(k')^{-1}.
\]
Normalization puts the first factor on the left in \(N_P\), so \(m^{-1}n\)
is integral. Additivity of `leviHeight` proves equality of the heights.
`height_eq` applies this argument to the chosen decomposition and any
given decomposition. `height_pair` then gives
\(\exp\langle\chi,H_P(u j(m) k)\rangle=|\chi(m)|_F\).

`height_mul` conjugates the unipotent factor by \(j(m)\) to obtain
\[
  H_P(j(m)g k)=H_{\widetilde M}(m)+H_P(g).
\]
The shift is independent of the chamber. Taking \(m=1\) and using the
zero extension off the chambers gives `height_right` as an equality of
functions. Substitution proves `weight_right` for `twistedWeight`.
