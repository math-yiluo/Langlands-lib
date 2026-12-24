# The infinite-place idèle cocycle

`Index.tateInfinite` gives the archimedean inputs to the full idèle
version of the Shapiro class $\alpha_2(E,S)$ in Kaletha, *Global rigid
inner forms* (2018), §3.1. Fix an infinite place $v$ of $F$ and the
place $w$ of $E$ determined by the chosen embedding of closures. Write
$D$ for the quotient of the absolute local group at this level.

By `toGal_infinite`, the inclusion of $D$ in the global Galois group
agrees with restriction through the given embedding. A nonidentity
$d\in D$ must come from complex conjugation over a real place.
The image of $d$ acts by conjugation on the complex embedding defining
$w$, hence also on the representative embedding $w.\mathrm{embedding}$.
This implies that $D$ has at most one nonidentity element and that the
single-place idèle $s_w$ with value $-1$ at $w$ is fixed by $D$.

The normalized cocycle is $1$ whenever either argument is $1$. At the
pair of nonidentity elements its value is $s_w$. This is the sign
factor set for the nontrivial real extension. It gives the trivial
cocycle when the local extension is trivial. The cocycle identity in
the only case with all arguments nonidentity reduces to invariance of
$s_w$ and the square of conjugation being the identity.

The comparison `tateInfinite_compatible` **assumes**
`ClassFieldTheory.Global.RealFundamentalClassStatement`. For the
normalized global representative $y$ and the image $c$ of $d\ne 1$,
that statement gives $p(s_w)=b\,c(b)\,y(c,c)$ in idèle classes. The
comparison cochain takes the value $1$ at $1$ and this $b$ at $d$.
Its differential gives compatibility in degree two with the
restriction of `tateGlobal`. The definition of the cocycle itself is
unconditional.
