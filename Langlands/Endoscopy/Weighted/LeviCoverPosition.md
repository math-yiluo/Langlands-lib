# Good position of `K_SC` on `L_sc` from reductive models of the preimages of Levi subgroups

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, p. 146: "D'après la décomposition d'Iwasawa, on
peut décomposer la variable d'intégration en \(x=luk\), où \(l\in
G_{X,sc}\backslash L_{sc}(F)\), \(u\in U_{Q_L}(F)\) et \(k\in K_{SC}\)", and
"Parce que \(K_{SC}\) est en bonne position par rapport à \(L_{sc}\) …".

The source uses the good position of \(K_{SC}\) with respect to \(L_{sc}\)
and the Iwasawa decomposition of \(L_{sc}(F)\) without proof. The statement
`LeviCoverPositionReductionStatement` records that these facts, in the form
`LeviCoverPositionStatement` (module
`Langlands.Endoscopy.Weighted.LeviCoverHeightInputs`), follow from
`CoverLeviModelStatement` (module
`Langlands.GroupScheme.IntegralModel.CoverLeviModel`): over a nonarchimedean
local field \(F\), the preimages \(L_{sc}\supseteq R_{sc}\) in the simply
connected cover of Levi subgroups \(L\supseteq R\) containing a maximal torus
with a reductive model have reductive models \(\mathcal L\) and
\(\mathcal R\), with a model morphism \(\mathcal R\to\mathcal L\), such that
\(\mathcal L(\mathcal O)\) is the preimage of the integral points of the
model of the ambient group and
\(\mathcal R(\mathcal O)=R_{sc}(F)\cap\mathcal L(\mathcal O)\).

## Statement

`LeviCoverPositionReductionStatement` is the implication

`CoverLeviModelStatement → LeviCoverPositionStatement`

in the universes `u` (of the field \(F\)), `v`, `w` and `w'` (those of
`LeviCoverPositionStatement`). This file states the implication and does not
prove it.

## Derivation

The derivation is internal to the Library; it follows the way the source
combines the Iwasawa decomposition with the good position of \(K_{SC}\).
Apply `CoverLeviModelStatement` to the model of \(D\) whose integral points
are \(K_\eta\), the maximal torus of `CentralizerModel`, the simply connected
cover \(D_{SC}\to D_{der}\to D\), \(L=L_Q\) (the centralizer of a cocharacter
of \(A_R\)) and \(R\) (the centralizer of \(A_R\)). This gives the models of
\(L_{sc}\) and \(R_{sc}\), whose integral points are the preimages of
\(K_{SC}\). For a cocharacter \(\nu'\) of \(A_R\) regular for the roots of
\(L_Q\), apply the Iwasawa decomposition along a central cocharacter of a Levi
subgroup (`LeviCocharacterIwasawaStatement`, module
`Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa`, proved by
`Langlands.GroupScheme.leviCocharacterIwasawa`) to \(L_{sc}\supseteq R_{sc}\)
and to a cocharacter of \(R_{sc}\) whose centralizer in \(L_{sc}\) is
\(R_{sc}\) and whose dynamic unipotent subgroup maps into \(U_{L_Q}(\nu')\).
