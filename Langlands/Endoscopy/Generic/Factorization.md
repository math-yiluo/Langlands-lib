# The endoscopic extension in matrix coordinates

In the proof of Theorem D.1.2, Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, pp. 180 and 183, take the endoscopic datum and
factored parameter corresponding to a nonidentity component class.
`FactorizationStatement` isolates the construction on the dual side for
a semisimple representative $x$ in the centralizer of a tempered
parameter $\varphi$. The construction also applies to the identity.

Use the Weil form of the L-group as in `Generic.Parameter`. Write
$D$ for the dual group and $H=Z_D(x)^\circ$. There exists a
`TemperedParameter.Factorization` at $x$ whose embedding has image

$$
H\,\varphi(L_F).
$$

Here $L_F$ denotes `Parameter.LSource` for the given Weil group and
local kind. The parameter normalizes $H$, since its image normalizes
$D$ and centralizes $x$. The part of the parameter lying over the
identity of Weil belongs to $H$ by connectedness of the image of the
Deligne factor. Thus the product above is a subgroup with kernel $H$
over Weil, and it can carry the same parameter in matrix coordinates.

The statement describes the extension, embedding, and tempered
factorization. Realizations on rational points, packets and their
character identities are separate inputs to the genericity argument.
