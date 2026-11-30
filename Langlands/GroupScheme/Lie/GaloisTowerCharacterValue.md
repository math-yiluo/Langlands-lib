# Character values of conjugate points in a tower of base changes

Let \(k\subset L\subset M\) be fields, \(S\) a commutative group scheme
over \(k\), \(T=S_L\) its base change and \(T_M=(S_L)_M\) the iterated
base change. Let \(\sigma\) be an automorphism of \(L/k\) and \(\tau\) an
automorphism of \(M/k\) with \(\tau(x)=\sigma(x)\) for \(x\in L\).
The group \(\operatorname{Aut}(L/k)\) acts on \(T(L)\) through the
coefficients (`rationalConjugate`) and semilinearly on the Lie algebra
\(\operatorname{Lie}(T)(L)\), the kernel of \(T(L[\varepsilon])\to T(L)\)
(`Lie.baseChangeGaloisEquiv`). A point \(g\in T(L)\) has a geometric
extension in \(T_M(M)\), namely `rationalCoeffEquiv M _ (rationalExtend L M T g)`,
and a tangent vector \(x\) has the geometric extension
`(Lie.kernelBaseChangeLinearEquiv L M T M).symm (lieKernelMapLinear T (Algebra.ofId L M) x)`
in \(\operatorname{Lie}(T_M)(M)\).

## Results

`exists_characterValue_galois`: assume \(S\to\operatorname{Spec}k\) is
affine. For every character \(\chi\) of \(T_M\) there is a character
\(\chi'\) of \(T_M\) such that, for all \(g\in T(L)\) and all
\(x\in\operatorname{Lie}(T)(L)\),

\[
\chi\bigl((\sigma g)_M\bigr)=\tau\bigl(\chi'(g_M)\bigr),\qquad
d\chi\bigl((\sigma x)_M\bigr)=\tau\bigl(d\chi'(x_M)\bigr).
\]

Here \(\chi(g_M)\in M^\times\) is `Lie.characterValue`, read in \(M\), and
\(d\chi(x_M)\in M\) is the coefficient of \(\varepsilon\) of the value of
\(\chi\) on the dual-number point \(x_M\). The character \(\chi'\) is the
conjugate of \(\chi\) by \(\tau^{-1}\) for the action of
\(\operatorname{Aut}(M/k)\) on the characters of \(S_M\), carried to
\(T_M\) by the comparison `towerBaseChangeIso` of \((S_L)_M\) with \(S_M\).
It does not depend on \(g\) or \(x\).

`galoisTowerCharacterValue` proves the proposition
`GaloisTowerCharacterValueStatement` of the module
`Langlands.GroupScheme.Lie.GaloisTowerCharacterValueStatement`, which
quantifies `exists_characterValue_galois` over all such \(k,L,M,S,\sigma,\tau\);
it applies `exists_characterValue_galois` to the given data.

`characterValue_galoisRepresentation_untwist`: let \(M/k\) be a field
extension, \(\tau\) an automorphism of \(M/k\), \(T\) a commutative group
scheme over \(k\) and \(\psi\) a character of \(T_M\). Let \(A\) be a
commutative \(M\)-algebra, also a \(k\)-algebra with
`IsScalarTower k M A`, and \(\theta\) a \(k\)-algebra endomorphism of \(A\)
with \(\theta(\tau(m)\cdot 1)=m\cdot 1\) for \(m\in M\). If
\(t,t_0\in T_M(A)\) have images \(\bar t,\bar t_0\in T(A)\)
(`Lie.affineBaseChangeEquiv`) with \(\theta_*\bar t=\bar t_0\)
(`Lie.affineMap`), then \(\theta\bigl((\tau\psi)(t)\bigr)=\psi(t_0)\) in
\(A^\times\), where \(\tau\psi\) is
`characterLattice.galoisRepresentation k M T τ ψ`. No affineness is
assumed here.

## Proofs

*The untwisting formula.* The Library theorem
`Lie.characterValue_galoisRepresentation` evaluates \(\tau\psi\) at \(t\)
as \(\psi\) at the same point regarded over the test algebra \(A\) whose
\(M\)-structure is precomposed with \(\tau\) (`Lie.galoisTestPoint`,
`Lie.GaloisTestAlgebra`). The endomorphism \(\theta\) is an \(M\)-algebra
map from that twisted algebra to \(A\). Character values are natural in
the test algebra (`CocharacterDatum.characterValue_affineMap`), and the
image of the twisted point under \(\theta\) is \(t_0\): both have the same
image in \(T(A)\), by `Lie.affineBaseChangeEquiv_naturality` and
`Lie.affineBaseChangeEquiv_galoisTestPoint`.

*The tower.* For a point \(s\) of \((S_L)_M\) over \(A\), its image in
\(S_M(A)\) under `towerBaseChangeIso` and then in \(S(A)\) is the point
with underlying scheme morphism \(s\) followed by the two projections
(`towerBaseChangeIso_hom_fst`). Every character \(\chi\) of \((S_L)_M\)
is the pullback of \(\tau\psi'\) for \(\psi'=\tau^{-1}\psi\), where \(\psi\)
is the character of \(S_M\) corresponding to \(\chi\); the value of a
pulled-back character is the value of the original one on the image point
(`Lie.characterValue_comp`). The untwisting formula therefore gives the following statement, for every \(M\)-algebra
\(A\) with a compatible \(k\)-algebra structure and every \(k\)-algebra
endomorphism \(\theta\) of \(A\) undoing \(\tau\) on scalars: if
\(\theta_*\) sends the image of \(s\) in \(S(A)\) to that of \(s_0\), then
\(\theta(\chi(s))=\chi'(s_0)\).

*Ring endomorphisms.* A ring endomorphism \(\varphi\) of an \(M\)-algebra
\(A\) with \(\varphi(\tau(m)\cdot 1)=m\cdot 1\) is a \(k\)-algebra
endomorphism for the \(k\)-structure through \(M\), since \(\tau\) fixes
\(k\). For such \(\varphi\) the hypothesis on \(s,s_0\) is the equality of
scheme morphisms
\(\operatorname{Spec}\varphi\circ(s\text{ followed by the projections})
=(s_0\text{ followed by the projections})\) to \(S\).

*Points.* Take \(A=M\) and \(\varphi=\tau^{-1}\). The geometric extension
of \(g\) followed by the projections is \(\operatorname{Spec}(L\to M)\)
followed by the coefficient point of \(g\) (`rationalExtend_fst`), and the
coefficient point of \(\sigma g\) is that of \(g\) preceded by
\(\operatorname{Spec}\sigma\) (`baseChangeCoeffEquiv_rationalConjugate`).
The required equality follows from
\(\tau^{-1}\circ(L\to M)\circ\sigma=(L\to M)\).

*Tangent vectors.* Take \(A=M[\varepsilon]\) and \(\varphi\) the map
induced by \(\tau^{-1}\) on both coefficients. The geometric extension of
\(x\) followed by the first projection is
\(\operatorname{Spec}(L[\varepsilon]\to M[\varepsilon])\) followed by
\(x\), and \(\sigma x\) followed by the projection to \(S\) is \(x\)
followed by that projection and preceded by
\(\operatorname{Spec}\sigma[\varepsilon]\); both come from the definitions
of the base-change comparison of Lie kernels and of
`Lie.baseChangeGaloisEquiv`. The same identity of ring maps, applied to
both coefficients, concludes.

Finally \(\tau^{-1}(a)=a'\) is rewritten as \(a=\tau(a')\).

## Use

For a torus over a nonarchimedean local field \(F\), with
\(L=F^{\mathrm{ur}}\) and \(M=F^{\mathrm{sep}}\), the theorem shows that a
condition on the values of all geometric characters which is invariant
under the valuation-preserving automorphisms of \(F^{\mathrm{sep}}\) is
preserved by the action of \(\operatorname{Gal}(F^{\mathrm{ur}}/F)\) on
points and on the Lie algebra. This is the functoriality under field
automorphisms used implicitly for the isomorphism of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition B.6.9 (printed
pp. 673–675), in the proof of Theorem 13.5.1 (printed p. 476), where the
isomorphism over \(F^{\mathrm{ur}}\) is said to be Galois equivariant. The
statements and proofs of this file are not taken from that source.
