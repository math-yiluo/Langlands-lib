# Choosing a toral lift by a Weyl translate

`Langlands.Ngo.standardToralLift` proves
[`StandardToralLiftStatement`](StandardToralLift.md). Let \(X\) be the full
character lattice of the pinned torus, \(W\) its Weyl group and
\(R=\operatorname{Sym}_k(k\otimes_{\mathbb Z}X)\). Write \(L_\chi\) for
`toralLinear k χ`, the image of \(1\otimes\chi\) in \(R\).

## Extending the quotient point

For any finite free \(X\) and finite \(W\) as in `exists_toralLift`,
`toralAlgebra_finite` makes \(R\) finite over \(R^W\), so the inclusion is
integral. A basis of \(X\) gives a polynomial presentation of \(R\) in finitely
many variables over \(k\). Since \(k\) is algebraically closed,
`FiniteBijectivePoints.exists_algHom_comp_eq` therefore extends the given
\(a:R^W\to k\) to \(x:R\to k\). This works even when the discriminant
vanishes at \(a\).

## Choosing the vanishing roots

For the split pinning, `IsSplitTorus.exists_cocharacterCoordinates` identifies
the cocharacter lattice with a finite product of copies of \(\mathbb Z\).
The perfect pairing `p.rootDatum.toPerfPair` identifies \(X\) with the
integral dual of the cocharacter lattice. Both lattices are thus finite free.
The pinning supplies reducedness and a finite set of roots. Applying
`weylOrderUnit` under `GoodCharacteristic`
gives finiteness of \(W\) and invertibility of \(|W|\) in \(k\).

Apply `toralZeroSubsystem` to the additive map
\(t(\chi)=x(L_\chi)\). It gives \(w\in W\) and an additive
\(\ell:X\to\mathbb Q\) nonnegative on the pinned simple roots, with
\(t(w\alpha)=0\) exactly when \(\ell(\alpha)=0\) for each root \(\alpha\).
Set \(y=x\circ\operatorname{toralAction}(w)\). This action fixes every
\(b\in R^W\), so \(y(b)=x(b)=a(b)\). On linear forms, `toralAction_linear`
gives
\[
  y(L_\alpha)=x(L_{w\alpha})=t(w\alpha).
\]
Thus \(y\) has precisely the required vanishing roots. Finally, the
bijection `toralTangent` over \(k\) gives a vector \(\xi\) representing
\(y\). For every character \(\chi\), the coefficient of \(\varepsilon\) in
\(\chi(\xi)\) is \(y(L_\chi)\), as required by `IsToralTangent`.
