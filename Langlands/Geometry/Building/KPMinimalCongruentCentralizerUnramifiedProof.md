# The Galois-equivariant centralizer Moy–Prasad isomorphism over `F^ur`

`minimalCongruentCentralizerUnramifiedIsomorphism` proves
`MinimalCongruentCentralizerUnramifiedIsomorphismStatement` of the module
`KPMinimalCongruentCentralizerUnramifiedStatement`, at an arbitrary universe
`u`. This is the centralizer component of Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach*, Theorem 13.5.1 (1), over the maximal unramified
extension \(K\) of \(F\).

## The statement

Let \(P\) be a parahoric building datum of an affine group \(G\) over a
nonarchimedean local field \(F\), and \(Z=Z_G(S)\) the centralizer of its
maximal split torus. Let \(x_0\) be the point of the building of \(Z_K\) given
by the chosen unramified apartment lift. For every hypothesis
`hZ : CentralizerModelStatement`, which supplies the centralizer models
\(\mathcal Z_t\), and all \(0<r\le s\) satisfying one of the three
alternatives of KP §13.5 (`MoyPrasadAlternative F G r s`), there is a
surjective homomorphism
\[
  \varphi : Z(K)_{x_0,r} \to \mathfrak z(K)_r/\mathfrak z(K)_s
\]
with kernel \(Z(K)_{x_0,s}\). Here \(Z(K)_{x_0,t}\) is the Moy–Prasad group of
\(Z_K\) at \(x_0\) with the minimal congruent torus filtration. The lattice
\(\mathfrak z(K)_t\) is the Lie lattice of
\(\mathcal Z_t\otimes\mathcal O_K\). The map \(\varphi\) commutes with every
\(\sigma\in\operatorname{Aut}(K/F)\): \(\sigma\) acts on \(Z(K)\) by
`rationalConjugate` and on \(\operatorname{Lie}(Z_K)\) by
`Lie.baseChangeGaloisEquiv`.

## The proof

The proof applies `minimalCongruentCentralizerUnramifiedIsomorphism_of_cases`
(module `KPMinimalCongruentCentralizerUnramifiedOfCases`) to two theorems:

- `minimalCongruentCentralizerUnramifiedIntegerShiftCase` (module
  `KPMinimalCongruentCentralizerUnramifiedIntegerShift`) proves
  `MinimalCongruentCentralizerUnramifiedIntegerShiftCaseStatement`, which is
  alternative (2): \(r=r_0+n\) with \(0\le r_0<1\), \(n\) a positive integer
  and \(r\le s\le r_0+2n\).
- `minimalCongruentCentralizerUnramifiedDoubleDepthCase` (module
  `KPMinimalCongruentCentralizerUnramifiedDoubleDepthProof`) proves
  `MinimalCongruentCentralizerUnramifiedDoubleDepthCaseStatement`, which
  covers alternatives (1) and (3). In (1), a maximally split maximal torus of
  \(G_K\) is weakly induced and \(s\le 2r\). In (3), \(s\le 2r\le r+1\).

The assembly theorem splits `MoyPrasadAlternative` into its three disjuncts.
It sends the second disjunct to the integer-shift case and the first and third
to the left and right branches of the double-depth case. Both case statements
keep the hypothesis `hZ` and the equivariance for
\(\operatorname{Aut}(K/F)\) of the target, so the proof term is the
application of the assembly theorem to the two case theorems, all at universe
`u`. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Source

The division into cases follows §13.5 and the proof of Theorem 13.5.1 (1),
printed pp. 474–476 (PDF pp. 505–507), in
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`. On
p. 475, alternative (2) uses Proposition A.5.19 on the depth-\(r_0\) model, and
alternatives (1) and (3) combine the torus and root comparisons over \(K\).
Page 476 states the Galois equivariance before descent to \(F\). Under
alternative (2) the book works over \(F\) directly. The integer-shift case
over \(K\) applies the same congruence construction after unramified base
change of the model. The corrections `kaletha-prasad-2024-corrections`,
SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
PDF pp. 49–50, change 13.5.2, 13.6.2 and 13.8.5 in Chapter 13 and do not change
Theorem 13.5.1 (1).
