# Character values of conjugate points in a tower of base changes: statement

This file states the proposition
`GaloisPointComparison.GaloisTowerCharacterValueStatement` and does not
prove it.

## The statement

Let \(k\subset L\subset M\) be fields in one universe, given as
`Algebra k L`, `Algebra k M`, `Algebra L M` with `IsScalarTower k L M`.
Let \(S\) be a commutative group scheme over \(\operatorname{Spec}k\)
(`CommGroupScheme (Spec (CommRingCat.of k))`) whose structure morphism is
affine (`IsAffineHom S.toGrp.X.hom`). Let \(\sigma\) be an automorphism of
\(L/k\) and \(\tau\) an automorphism of \(M/k\) with
\(\tau(x)=\sigma(x)\) for all \(x\in L\), written
`τ (algebraMap L M x) = algebraMap L M (σ x)`.

Write \(T=S_L\) for the base change
`(CommGroupScheme.baseChange (baseMap k L)).obj S` and \(T_M=(S_L)_M\) for
the iterated base change
`(CommGroupScheme.baseChange (baseMap L M)).obj T`, where `baseMap k L` is
\(\operatorname{Spec}(L)\to\operatorname{Spec}(k)\). The proposition
asserts: for every character \(\chi\) of \(T_M\)
(`characterLattice` of the iterated base change) there is a character
\(\chi'\) of \(T_M\) such that

- for every \(L\)-point \(g\in T(L)\) (`rationalPoints T.toGrp`),
  \[\chi\bigl((\sigma g)_M\bigr)=\tau\bigl(\chi'(g_M)\bigr)\quad\text{in }M,\]
- and for every tangent vector \(x\in\operatorname{Lie}(T)(L)\), the
  kernel of \(T(L[\varepsilon])\to T(L)\)
  (`Additive (lieKernel T.toGrp L)`),
  \[d\chi\bigl((\sigma x)_M\bigr)=\tau\bigl(d\chi'(x_M)\bigr)\quad\text{in }M.\]

The same \(\chi'\) serves for all \(g\) and all \(x\).

## The objects

- *Conjugate point.* \(\sigma g\) is `rationalConjugate k L S.toGrp σ g`,
  the action of \(\sigma\) on \(T(L)\) through the coefficients.
- *Geometric extension of a point.* \(g_M\) is
  `rationalCoeffEquiv M (baseChanged L M T.toGrp) (rationalExtend L M T.toGrp g)`:
  `rationalExtend` sends \(g\) to the \(M\)-point of the base change of
  \(T\) along \(\operatorname{Spec}M\to\operatorname{Spec}L\), and
  `rationalCoeffEquiv` reads it as a point with coefficients in \(M\).
- *Character value.* \(\chi(y)\in M^\times\) is `Lie.characterValue χ y`,
  coerced to \(M\).
- *Conjugate tangent vector.* \(\sigma x\) is
  `Lie.baseChangeGaloisEquiv k L S.toGrp σ x`, the \(\sigma\)-semilinear
  action of \(\sigma\) on the Lie kernel of \(T\).
- *Geometric extension of a tangent vector.* \(x_M\) is
  `(Lie.kernelBaseChangeLinearEquiv L M T.toGrp M).symm
  (lieKernelMapLinear T.toGrp (Algebra.ofId L M) x)`: the image of \(x\)
  under the coefficient change \(L[\varepsilon]\to M[\varepsilon]\), read
  in the Lie kernel of the base change of \(T\) to \(M\).
- *Differential.* For a tangent vector \(y\) of \(T_M\) over \(M\),
  \(d\chi(y)\) is the coefficient of \(\varepsilon\) of the value
  \(\chi(y)\in M[\varepsilon]^\times\) of \(\chi\) on the dual-number point
  \(y\), written `(Lie.characterValue χ y.toMul.val).val.snd`.

The affine hypothesis on \(S\) gives the Lie kernels their module
structures (`lieKernelModule`) and is required by
`Lie.kernelBaseChangeLinearEquiv`. The two `haveI` clauses of the
proposition supply the affineness of the structure morphisms of \(T\) and
of the base change of \(T\) to \(M\), as base changes of affine morphisms;
they are proofs, not further hypotheses. No hypothesis is made on the
fields (no finiteness, separability, normality or Galois condition) and
none on \(S\) beyond commutativity and the affine structure morphism; in
particular \(S\) need not be a torus.

## Origin

The proposition is the functoriality of character values under field
automorphisms that underlies the Galois equivariance of the Moy–Prasad
isomorphism in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023). In the proof of Proposition B.6.9 (printed pp. 673–675) the
isomorphism over a Galois extension \(\ell/k\) with group \(\Theta\) is
asserted to be equivariant "by functoriality" (printed p. 674), and the
proof of Theorem 13.5.1 (printed p. 476) uses that the isomorphism over
\(K=k^{\mathrm{ur}}\) is \(\operatorname{Gal}(K/k)\)-equivariant. With
\(k=F\), \(L=F^{\mathrm{ur}}\) and \(M=F^{\mathrm{sep}}\), the proposition
shows that a condition on all geometric character values which is
invariant under automorphisms of \(F^{\mathrm{sep}}\) extending elements
of \(\operatorname{Gal}(F^{\mathrm{ur}}/F)\) is preserved by the action of
\(\operatorname{Gal}(F^{\mathrm{ur}}/F)\) on points and tangent vectors.
Kaletha–Prasad do not state this proposition; its formulation for an
arbitrary commutative group scheme with affine structure morphism and an
arbitrary tower of fields is derived from that use.

Source: `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
Proposition B.6.9 and its proof (printed pp. 673–675) and the proof of
Theorem 13.5.1 (printed p. 476).
