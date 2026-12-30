# Induced normalization for an arbitrary finite extension

Let $D$ be a normalized family for a projection $\rho$ with reciprocity
$r$. Fix a finite extension $K/F$ in characteristic zero and any embedding
$j:K\hookrightarrow\overline F$. Put $E=j(K)$ and let $e:E\simeq K$ be
the inverse of the isomorphism onto this image. The subgroup
`weilSubgroup ρ j.fieldRange` is the stabilizer of $j$. The homomorphism
`extensionReciprocity j r` on this subgroup is $e\circ r_E$ on units.

For $T=\operatorname{Res}_{K/F}\mathbb G_m$, a continuous cocycle $z$
for the dual of $T$, and $w$ in this subgroup,
`NormalizedFamily.induced_extension` gives

$$D_T(z)\big(e(r_E(w))\big)=z(w)(\nu_j).$$

Here `extensionPointsEquiv` identifies $T(F)$ with $K^\times$ and
`embeddingCocharacter j` is $\nu_j$, the indicator of $j$. For the
inclusion of an intermediate field this is the identity embedding
coordinate. The embedding is arbitrary, so this formulation works for
each finite separable extension supplied as an $F$-algebra.

The proof pulls $z$ back along the Weil restriction isomorphism from
$e$ using `cocharacterCocycleEquiv` and `cocharacterCocycle_pullParameter`.
Naturality reduces the assertion to the induced formula on $E$. The two
comparison lemmas in `EmbeddingCoordinates` carry the point to
$e(r_E(w))$ and the identity cocharacter to $\nu_j$, since $j\circ e$
is the inclusion of $E$.

`NormalizedFamily.law_induced_extension` gives the same formula for
`MW.TorusLaw`. It applies `law_assign` and the preceding result, with
$\nu_j$ sent to the algebraic fundamental group by `torusToFundamental`.
