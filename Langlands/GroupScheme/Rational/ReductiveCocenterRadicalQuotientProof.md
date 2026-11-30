# Proof of the cocenter comparison

The theorem `reductiveCocenterRadicalQuotient` proves
`ReductiveCocenterRadicalQuotientStatement`: for a connected reductive group
\(G\) over a field \(k\), with geometric solvable radical \(r:R\to G\),
derived subgroup \(d:D\to G\) and a torus \(q:G\to Q\) that is the fppf
quotient of \(G\) by \(D\), the composite \(q\circ r\) is the fppf quotient
of \(R\) by \(R\times_G D\), and pullback along \(q\) is a bijection on
characters. This is the identification
\(G/\mathcal{D}G\simeq R(G)/(R(G)\cap\mathcal{D}G)\) and the preceding
identification of \(X^*(G)\) with the characters of \(G/\mathcal{D}G\) in
David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026, V.2.2, printed p. 105 (PDF p. 111). Renard deduces
the isomorphism from \(G=R(G)\mathcal{D}G\); the Lean proof follows the same
route.

## Inputs

- `reductiveRadicalCenter` gives that \(R\) is a torus (and \(r\) is
  central); `IsTorus.isConnectedReductive_of_fieldSplitting` then gives that
  \(R\) and \(Q\) are affine, and `IsTorus.smooth` that they are smooth.
- `reductiveRadicalDerivedProduct` gives surjectivity of the multiplication
  map `subgroupProductMap r d` from \(R\times D\) to \(G\).
- The fppf quotient hypothesis on \(q\) gives surjectivity of \(q\) and
  identifies the range of `kernelι q` with the range of \(d\).
  `IsDerivedSubgroup.comp_eq_one` gives \(q\circ d=1\).

## Surjectivity

Since \(q\circ d=1\), composing the product map with \(q\) gives
\(q(xy)=q(x)\) on \(R\times D\): the composite equals the first projection
\(R\times D\to R\) followed by \(q\circ r\). The left side is a composite of
surjective scheme maps, so `Surjective.of_comp` makes the underlying map of
\(q\circ r\) surjective.

## Flatness and finite presentation

\(Q\) is smooth over the field, hence reduced
(`SmoothReducedProof.isReduced_of_smooth_over_field`). A surjective map is
dominant, and `IsSchemeTheoreticallyDominant.of_isDominant` upgrades this to
scheme-theoretic dominance because the target is reduced. The theorem
`DominantHom.flat_surjective` for homomorphisms of affine finite type groups
with smooth target then makes \(q\circ r\) flat. The map is locally of finite
type, because \(R\) is of finite type over \(k\) and
`locallyOfFiniteType_of_comp` cancels the structure map of \(Q\). Being
locally of finite type over \(k\), \(Q\) is locally Noetherian
(`LocallyOfFiniteType.isLocallyNoetherian`), so the map is locally of finite
presentation.

## The kernel

`range_kernelι_comp_eq_comap` identifies the range of the kernel of
\(q\circ r\) with the inverse image along \(r\) of the range of the kernel of
\(q\). The quotient hypothesis rewrites the latter as the range of \(d\), and
`range_subgroupIntersectionFst_eq_comap` identifies the inverse image of the
range of \(d\) along \(r\) with the range of the first projection
`subgroupIntersectionFst r d` of the actual pullback \(R\times_G D\). These
four properties are the definition of `RelativeRoot.IsFppfQuotient` for
\(q\circ r\).

## Characters

Because the range of \(d\) is `derivedSubgroup G`, the same \(q\) defines a
`Geometry.Building.Kottwitz.Cocenter` of \(G\). Its theorems
`Cocenter.characterRestrict_injective` and
`Cocenter.characterRestrict_surjective` give that `characterRestrict q` is
bijective.
