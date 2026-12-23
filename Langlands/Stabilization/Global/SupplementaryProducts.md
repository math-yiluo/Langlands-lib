# Supplementary vanishing from localized character expansions

`SupplementaryProductsStatement` gives a criterion for the supplementary comparison of Arthur, *The endoscopic classification of representations*, Corollary 3.5.3, pp. 163–164, (3.5.12), using the product expansion (3.5.9)–(3.5.11) on pp. 161–162. For the unitary case see Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 98–100, (4.3.26) and Proposition 4.3.9, (4.3.31). The comparison is applied separately with the chosen endoscopic embedding.

## Hypotheses

Fix a compatible family system $A$, an expansion $E$ into irreducible characters with nonnegative real coefficients and a distinguished place realization $Y$ as in `SupplementaryTraces`. The distinguished member must agree under the test and family identifications. The expansion is bounded by Hecke type. `Expansion.positive` uses the same representations, Haar measures, individual labels and coefficients on $A$. Its coordinate at $l$ is the endoscopic datum of the piece containing $l$.

Each $l$ must be active in some `Expansion.AtLocalization`. The choice can depend on $l$. Its finite set of places includes the distinguished place $q$. The hypotheses are the product and local harmonic analysis inputs of `HeckeProductRows`, the finite sets closed towards leading orbits of `HeckeLocal`, and the following two identifications.

* At each place the local entries and leading orbits agree, up to the indicated orbit equivalence, with a standard character expansion as in `OrbitProducts`. The identification preserves the whole entry, including the positive counting constants.
* When the distinguished datum $e$ belongs to the active endoscopic set, each supplementary lifted trace with nontrivial $R$-element, evaluated after local restriction to $e$, is a scalar multiple of a descended local trace at a nontrivial orbit. The scalar is independent of the local compatible family. This formulation allows a change of lift. No such identification is required at an inactive datum.

`SupplementaryLemmas` lists the comparison results used in the deduction. In particular, the selection of orbits on products uses `SupplementarySectionsStatement`. Positivity comes from leading terms as in Arthur, pp. 157 and 160, with the identity lift and the normalization of `OrbitProducts`. No same-degree endoscopic character identity or multiplicity formula occurs in these hypotheses.

## Conclusions

The first conclusion is `E.Isolates P`. It provides a finite block through any prescribed global index, with the complementary factors of its probes allowed to vary and with the required annihilation of every specified finite list of nontrivial supplementary terms.

For the second conclusion assume that the member projection at $e$ is onto and that the expansion presents the pieces of the spectral side. `AtPlace.StandardModels` asks for the standard module realization of `StandardTraceInterpolation` for each finite set of distinguished triple labels. The averaging used there divides by the order of the finite averaging set, and the lifted traces here are those of $Y$.

Then the spectral side satisfies `Embeds` and `SupplementaryVanishing` for the given place data. In addition to the vanishing of the pieces and the supplementary coefficients on their specified finite set, the identity
\[
   B.\mathrm{lhs}(X)=\sum_{\tau\in U}d_\tau(g)\Theta_\tau(f)
   \qquad \bigl(B.\mathrm{member}(X)=P.\mathrm{prod}(f,g)\bigr),
\]
with $d_\tau=0$ on the trivial $R$-elements in $U$, forces every individual coefficient $E.c(l)$ to vanish. The supplementary sum here has the finite support of the place comparison. The statement does not assert a localization, a standard module realization or a presentation of the spectral side for an arbitrary global parameter.
