# Two-place specialization and transport of the comparisons

`criticalGlobal` obtains the global data from `Production` on the given matched row. It applies `CriticalFormsStatement` before any choice of global forms, obtaining a determinant map \(\rho\) and a bijection \(\alpha\) from the projected sign group. `Produces` at this pair supplies local distributions indexed by \(i\mapsto\alpha(i)\).

`PureTwoPlaceStatement` constructs the component forms \(X\) and the joint complement for the distinguished finite place and the chosen archimedean factor. Its identities and pure products allow the second part of `CriticalFormsStatement` to run on the test `D.places.test D.admissible D.split`. The separation and product conclusions, together with the matching geometric data, give the hypotheses of the pair constructors on this same \(X\).

For Arthur the proof transports the products along the supplied term equalities, and transports genericity as well on the exceptional and companion branches. For Mok it first obtains the isomorphism for each admissible labeling from \(\rho\), then applies the corresponding constructor. `labelledProducts` transports the products along equality of the dependent pairs consisting of the term system and that isomorphism. This works for both sides of the doubled pair.
