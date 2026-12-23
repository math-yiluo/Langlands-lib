# The quotient of the two root parameters

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
p. 67 in the proof of Proposition 4.5.1, uses $r_p^G(r_p^H)^{-1}$ as the
parameter of the genuine character for the roots outside $H$. This statement
separates the literal equality for compatible choices from its interpretation
up to conjugacy. It uses the finite products of Kaletha, *On L-embeddings and
double covers of tori over local fields*, §§3.3–3.4, especially Definitions
3.3.2, 3.3.3 and 3.4.5.

`CoverDatum.RootInclusion` embeds one signed Galois set in another on the
same torus, preserving character labels. The gauge is restricted by inverse
image. `Restricts` means that a Weil choice uses precisely the representatives
lying in the subset, both levels of coset choices from the larger set and the
induced positive indices. This distinguishes the chosen representatives from
the gauge used to write the parameter.

`RootParameterStatement` takes two such inclusions with complementary
images. Write $G$ for the full datum, $H$ for the first part and $Q$ for
the complement. The Tits products and changes of gauge on $Q$ are the
quotients of the corresponding products for $G$ and $H$. Any Weil choice
on $G$ restricts to choices on both parts. For these choices, common Artin
maps and restricted character functions, in the gauge induced by $p$,
$$
r_p^Q(w)=r_p^G(w)/r_p^H(w).
$$
All these product formulas make sense without reciprocity or continuity
hypotheses on the character functions. With the `ParameterFormulas` and
continuous $\chi$-data on both parts, independent Weil choices on $H,Q$
give the same quotient up to a principal cocycle. Explicitly there is one
$a$ in the dual torus such that for every $w$,
$$
r_p^G(w)/r_p^H(w)=a\,r_p^Q(w)\,q(w)(a^{-1}).
$$
The application uses the absolute roots of two groups on an identified
torus with the smaller root set embedded into the larger one. The abstract
formulation also allows repeated labels.
