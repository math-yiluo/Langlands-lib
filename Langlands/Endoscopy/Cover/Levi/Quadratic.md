# The norm-one torus as a twisted Levi of SL₂

The opening of §6 of T. Kaletha, *On L-embeddings and double covers of
tori over local fields*, Amer. J. Math. 148 (2026), p. 1277, allows the
parabolic to be defined over an extension of the ground field. It mentions
maximal tori as examples. The source is `kaletha-tori-double-covers-2026`,
SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

`QuadraticLevi.GeometryStatement` specializes this observation and adds a
ground-field obstruction. The statement is algebraic and works over any
field $F$ of characteristic zero, in particular over local fields of that
characteristic. For a nonsquare $d$, put $E=F[η]$ with $η^2=d$ and take
$S=\ker(N_{E/F}:\operatorname{Res}_{E/F}\mathbf G_m\to\mathbf G_m)$.
The [multiplication representation](../../EllipticSL2/Scheme.md) `schemeEmbed d`
in the basis $(η,1)$ is

$$x+yη\longmapsto \begin{pmatrix}x&y\\dy&x\end{pmatrix}.$$

Exchanging the basis vectors places $dy$ in the upper right. This change
has determinant $-1$ and no rational SL₂-conjugacy between the two choices
is presumed. All the conclusions use the displayed inclusion.

[`IsLeviIn i`](../../../Stabilization/Geometric/MultipleHom.md) requires a
parabolic over the indicated base field and a rational Levi factor whose
composite into the ambient group equals $i$.
The statement asserts [the twisted Levi predicate](RootPartition.md) over
$F$, splitting and `IsLeviIn` after extension to $E$, and failure of
both splitting and `IsLeviIn` over $F$.

The derivation uses the closed anisotropic maximal torus of
`EllipticSL2.scheme`. The two embeddings of $E$ into itself split the norm
kernel. A split maximal torus in a connected reductive group is its own
centralizer and its own split component, so `leviCentralizerCharacterization`
applies. Conversely, a rational Levi must centralize a split component and
be its full centralizer. Anisotropy makes that component trivial, while the
image of $S$ omits the lower unitriangular matrix with entry $1$ below the
diagonal. The nonsplitting assertion concerns $S$ as a torus. It imposes
no obstruction to a section of the signed double cover of $S(F)$.
