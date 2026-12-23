# Common cap maps on an intermediate extension

Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of
Proposition 7.7.4, restricts the graded local system on the larger
support to a strict local base. Intermediate extension and stalks then
carry the constant exterior factor to the smaller point. Here the
[endomorphism construction](CapExtension.md) is applied to evaluation
on actual perverse hearts. `heartStalk` evaluates ordinary stalk
cohomology of a perverse object.

`HasIntermediateCaps` asks for an auxiliary open immersion $j:U\to Y$
between noetherian schemes, restriction on hearts with intermediate
extension, and a perverse object $K$ on $Y$ with no boundary for this
restriction. The intended $K$ represents the sum of the columns after
pullback and a common normalization shift. The definition asks for the
following data.

* Coordinates identify the stalk of the restriction at a point of $U$
in degree $k+d$ with the larger row in degree $k$. They also identify
the stalks of $K$ at a point of $Y$ in degrees $m+d$ with the specialized
rows in degrees $m$, with the same integer $d$ throughout.
* Every intertwiner of the given local representation on the larger
row is the evaluation of a unique endomorphism of the restriction.
* For each smaller generator $v$ a single endomorphism of $K$ acts by
cap with $i(v)$ on the larger row and by cap with $v$ on every
specialized row.

The auxiliary points enter through the coordinates and the common
endomorphisms. No identification of the auxiliary scheme with a strict
localization is needed for this implication.

`HasIntermediateCaps.transport` translates the coordinate equations by
conjugation and applies `HasCapTransport.of_intermediate` to each
ordinary degree, assuming that the larger caps for $i(v)$ commute with
the local action. `HasRowSpecialization.of_intermediate_tate` deduces
this commutation from global cap equivariance and the locally fixed
image given by the [Tate splitting](../Support/StrictLocalTateSplitting.md).
Together with semisimplicity of the larger columns, descent to the
abelian quotient and a chosen homological lift, this gives
[the row specialization data](RowSpecialization.md). Realizing the
coordinates, the unique lifting property and the common maps is part of
the geometric input.
