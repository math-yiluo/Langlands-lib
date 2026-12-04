# Galois equivariance of the shallow torus Moy–Prasad comparison

Let \(F\) be a nonarchimedean local field, \(K\) its maximal unramified
extension (`inertiaFixedField F`) with integers \(O\), and \(S\) an
\(F\)-torus with base change \(T=S_K\). Let \(0<r<s\) with
\(s\le r+1\) and \(s\le 2r\).
`minimalCongruentMoyPrasad_shallow_galois` gives an isomorphism
\[
e:T(K)_r/T(K)_s\;\cong\;\mathfrak t(K)_r/\mathfrak t(K)_s
\]
of the quotients of the minimal congruent filtrations such that, if
\(e\) sends the class of \(g\) to the class of \(X\) and
\(\sigma\in\operatorname{Gal}(K/F)\), then \(\sigma g\in T(K)_r\),
\(\sigma X\in\mathfrak t(K)_r\), and \(e\) sends the class of
\(\sigma g\) to the class of \(\sigma X\). The Galois group acts on
points by `rationalConjugate` and on the generic Lie algebra by
`Lie.baseChangeGaloisEquiv` read through `GenericLie.equiv`. This is the
second clause of `MinimalCongruentMoyPrasadGaloisStatement`.

The theorem takes four statements as hypotheses:
`MinimalCongruentUnramifiedDescentStatement`,
`MinimalCongruentKernelImageStatement`,
`MinimalCongruentResiduePowerStatement` and
`CongruenceModelLieLatticeStatement`.

## Proof

`exists_descendedMinimalCongruentComparison` uses the descent and
kernel-image statements to choose smooth integral models \(M,N\) of
\(S\) over the integers of \(F\) and a homomorphism \(\varphi:N\to M\)
over the identity of \(S\). The integral points of \(M_O\) and \(N_O\)
are \(T(K)_r\) and \(T(K)_s\). Both special fibres over the residue
field of \(O\) are connected, and the kernel of the special fibre of
\(\varphi_O\) is smooth.

The points of the special fibre of \(M_O\) over the algebraically closed
residue field lift to commuting integral points by Henselian reduction.
Commutativity of the special fibre then follows from smoothness and
commutativity on those residue points.
`exists_affineCokernel_geometricComparison`,
applied to the special fibre of \(\varphi\) over the residue field of
\(F\) and to the special fibre of \(\varphi_O\), gives a smooth,
connected, commutative, affine quotient \(q_0:\overline M\to Q_0\) over
the residue field of \(F\), exact on geometric points and on Lie
algebras after extension of the residue field.

`pointLieQuotientGalois_of_descendedCokernel` is then applied to
\(M,N,\varphi_O,q_0\) and the restriction
`fixedFieldIntegerAlgAut` of \(\operatorname{Gal}(K/F)\) to \(O\). The
depth bounds give the three inclusions it requires.

- the first congruence subgroup of \(M_O\) is \(T(K)_{r+1}\)
  (`minimalCongruentCongruence`), which lies in \(T(K)_s\) since
  \(s\le r+1\).
- the Lie lattices of \(M_O\) and \(N_O\) are \(\mathfrak t(K)_r\) and
  \(\mathfrak t(K)_s\) (`lieLattice_eq_minimalCongruentLie`), and
  \(\mathfrak m_O\,\mathfrak t(K)_r=\mathfrak t(K)_{r+1}\)
  (`smul_lieLattice_eq_minimalCongruentLie`), which lies in
  \(\mathfrak t(K)_s\).
- the \(p\)th power maps \(T(K)_r\) into \(T(K)_s\) for \(s\le 2r\) and
  \(s\le r+1\), by the residue-power statement. The residue fields of
  \(F\) and \(K\) have the same characteristic \(p\).

The resulting `PointLieQuotientGalois` for the integral points and Lie
lattices of \(M_O,N_O\) is transported to the minimal congruent
subgroups and lattices by `PointLieQuotientGalois.congr` and unfolded by
`PointLieQuotientGalois.exists_equiv`.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition B.10.17, printed p. 695 (PDF p. 726), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The proof follows the comparison through
\(\overline{\mathscr T}_r/\operatorname{im}\overline{\mathscr T}_s\)
in the Library's corrected range. The bound \(s\le 2r\), together with
\(s\le r+1\), supplies the \(p\)th-power inclusion used to show that the
quotient is a vector group.
[Statement and depth bound](MoyPrasadStatements.md#4-corrected-kp-proposition-b1017--minimalcongruentquotientisostatement)

The descent of the models used to form the quotient over the residue
field of \(F\) is Remark B.10.15 in the authors' corrections of
1 November 2024, PDF p. 50, registered as
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
