# Restricting the special compact to a Levi

`Facet.LeviBaseStatement` is the special point compatibility needed
when the parabolic calculation of Waldspurger, *Endoscopie et changement
de caractéristique, intégrales orbitales pondérées*, §§3.10–3.11 and
§5.3, is repeated inside a rational Levi. It expresses that compatibility
in the coordinates of `FacetBase`. The statement includes the existence
of a model of the smaller group with the specified compact. This is a
derived geometric assertion, stated here without proof.

Suppose \(L\hookrightarrow G\) is a Levi of a rational parabolic, the
charts restrict along this inclusion, and the ambient chart realizes
the common transport and inherits its root vectors from a system of
words. At a fixed rational position \(v_0\), assume a `Chart.Base`
for \(G\). With the good characteristic and rank bounds of
`FacetAveraging`, there exists a `Chart.Base` for \(L\) at the same
position with integral subgroup

\[
 K_L=\{l\in L(F):\iota(l)\in K_G\}.
\]

In particular the new base includes the relative Weyl lifting condition
in `Chart.Special` and the full geometric Lie filtration fixer condition
in `Chart.Fixes`. The assertion concerns rational Levis and makes no
claim about arbitrary reductive subgroups.

`Chart.Base.changeModel` transports the base structure to any integral
model of the same group having the same integral points. Only the fixer
equality needs rewriting. Assuming `LeviBaseStatement`,
`Chart.fixes_iff_of_leviBase` rewrites the two fixer conditions as
membership in the indicated compact subgroups and applies the comap
identity.
