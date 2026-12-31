# Proof of composition at a chosen compact subgroup

Write $i$ for the composite scheme embedding of $N$ in $X$ and let
$z=j_L(z_Q)$, where $z_Q$ is the origin of the inner twisted chart.
The point formulas for the charts give
$$
i(n)z=j_L(j_Q(n)).
$$
The intertwining equation for $Q$, followed by the Levi square of $L$ at
$z_Q$, gives the twist equation at $z$ for $i$.

Apply `nestedTwistedCocharacter` to the successive charts. Its cocharacter
has centralizer represented by $i$, is fixed by the twisted adjoint action
at each of these composite points, and realizes the required unipotent
product on test schemes. Use `twistedParabolicModel` for this cocharacter.
`TwistedParabolicModel.toSchemeParabolic` chooses the induced radical
automorphism for each twisted adjoint action, so `SchemeParabolic.toCoordinates`
gives Levi coordinates at $K$ with the indicated embeddings.

The Iwasawa hypothesis applies to these coordinates. The composite case
of `sourceChartNormalization` now gives measured coordinates at $K$,
preserving both embeddings and the radical subgroup. Evaluating the
cocharacter's radical product on the base scheme gives the rational
points in the order $i_L(U_Q)U_L$. Apply the membership criterion to
$x^{-1}$ and invert the factors to obtain exactly $U_L i_L(U_Q)$.
