# Uniqueness of the reductive isomorphism

`Langlands.Endoscopy.Rigid.reductiveIsomorphismUniqueness` proves `ReductiveIsomorphismUniquenessStatement`, the uniqueness assertion of Kaletha, *Rigid inner forms of real and p-adic groups* (2016), §4.2, Step 3. The proof compares the **inverses** of the two given families on representatives of abelianized rigid cohomology. It uses z-extensions adapted to individual classes.

## Naturality and the simply connected case

For a valid object \(X=[Z\to G]\) with quotient \(\bar G\), write \(a_X(x)\) for the image of a rigid cohomology class \(x\) in abelianized cohomology. Given a morphism to \(Y\) inducing a surjection on the fundamental groups of the quotients, `ReductiveLattice` supplies a map \(m\) on the norm-zero subgroups. `inverse_natural` gives
\[
m\bigl(\iota_X^{-1}(a_X(x))\bigr)=\iota_Y^{-1}(a_Y(f_*x)).
\]
Indeed, choose a representative in \(\pi_1(\bar G)\) of the class on the left before applying \(m\). Its image represents the pushed class, so the given naturality on representatives proves the equality after applying \(\iota_Y\).

The local invariant implies characteristic zero. Thus `ReductiveObject.IsValid.isFppfQuotient` from `ReductiveQuotientProof` gives the scheme quotient by \(Z\). If \(\bar G_{\mathrm{der}}\) is simply connected, `ReductiveCocenter` constructs a morphism to a torus object using both cocenters. Both cocenter projections induce bijections on fundamental groups, hence `mapTor_injective` applies. On this torus object the two families agree by `TorusObject.IsValid.family_eq`, since both extend the same torus family. Applying inverse naturality and cancelling the injective lattice map proves `inverse_eq_of_sc`.

## Descent to an arbitrary object

For \(x\) on \(X\), `ReductiveLift` supplies a z-extension \(H\to\bar G\) and a rigid lift on \([Z\to P]\), where \(P=G\times_{\bar G}H\). `ReductivePullback` gives validity of this object. Its quotient is \(H\), with simply connected derived group. Thus the inverse values on the lifted class agree. The z-extension induces a surjection on fundamental groups by `centralTorusFundamentalExactness.zExtension`. Inverse naturality for \(P\to G\) therefore pushes this equality to \(x\), proving `inverse_eq`.

Every element of abelianized cohomology has a rigid representative by the quotient definition. Quotient induction gives equality of inverses everywhere, and bijectivity gives the asserted pointwise equality of the original families. The comparison uses only their common extension property and naturality, so it requires no further application of the torus family axioms.
