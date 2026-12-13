# Deck translates in the geometric fibre

`FreeGaloisTraceOnSheetStatement`, proved by `galoisTrace_on_sheet`, gives the
trace on one open point sheet under a freeness hypothesis at the chosen lift.
Let $f:Y\to X$ be a finite étale surjection with a finite Galois action
$\rho_i$ by automorphisms. Work over an algebraically closed field of prime
characteristic different from $\ell$. Let $Z$ be the fibre at a rational point
$x$, with projection $a:Z\to Y$ and proper structural map $p$. Let $b$ be a
rational point of $Z$ that is an open immersion. Assume that the stabilizer of
$a b$ is trivial. For $K=f^*M$ with $M$ in `LambdaAdicRealization.Realized`,
the composite

$$
b^*a^*K\longrightarrow Rp_!a^*K\xrightarrow{\mathrm{BC}^{-1}}x^*Rf_!K
  \xrightarrow{x^*\mathrm{Tr}} x^*M
$$

starting with inclusion of the sheet is the canonical comparison through
$(a b)^*K$ and $f a b=x$.

This follows from `pointSheetInclusion_galoisTrace` by constructing its family
of sheets. `liftDeck` regards the automorphisms as maps over the field.
`exists_disjoint_translates` lifts each translate of $a b$ by the universal
property of the fibre. The identity gives $b$ by uniqueness. A nonidentity
translate gives a different point by triviality of the stabilizer. Its image is
disjoint from that of $b$ since `rationalPoint_ext` determines a rational point
by the image of the unique point of the spectrum of the field. Each sheet is
proper as a section of a separated morphism.

For the inverse deck action on a finite geometric torsor, `inverseDeck_free`
proves the stabilizer condition by the uniqueness clause of
`IsFiniteGeometricTorsor` applied to the lift twice.
