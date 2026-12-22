# From the common-Levi integral to the maximal packet value

`Series.MatchesArthur` records the data needed to compare a Weyl integral
with a common-Levi integral on an unramified line. Its origin is the
factorization preceding Lemma A.6.1 of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, p. 151. We specialize to a lift
$w$ carrying the Levi to itself, with the same parabolic $P=MN$ at both
ends. This is the situation of the maximal arrow in Step 4 of Theorem
6.5.1. The normalization is that of §1.7, pp. 24–26.

## Compatibility on the line

Write $Q=w^{-1}Pw$ and let $C$ be an `ArthurSection` for $P,Q$.
The compact subgroup must agree with the one used to trivialize the
induced spaces. The character line has direction $C.\mathrm{direction}$.
Conjugation by the chosen representative must push the measure on
$(N\cap w^{-1}Nw)\backslash w^{-1}Nw$ to the specified measure on
$(wNw^{-1}\cap N)\backslash N$. On the nonempty intersection of the
two open convergence regions the Weyl multiplier must satisfy

$$m(s)=\kappa(s)\,C.\mathrm{factor}(s).$$

Here $\kappa$ is entire. In the factorization of §A.6 its value is the
epsilon factor at one half divided by the Langlands lambda factor, and
$C.\mathrm{factor}$ is the modified gamma factor divided by that epsilon
factor. The compatibility conditions involve no operator values.

## Recovering the value

`MatchesArthur.value` assumes that $M$ is closed, that the Weyl family
$R$ satisfies `MaximalReflection.Normalized` with normalizer $m^{-1}$ and
meromorphic coefficients on the whole line, and that $B$ satisfies
`ArthurSection.Regular` at the untwisted point. It proves

$$R(0)=\kappa(0)L(w)B_{Q\mid P},\qquad L(w)h(g)=h(w^{-1}g).$$

The compact chart of a section $f$ has value
$\exp(s\,C.\mathrm{height}(x))f(x)$ at $x$. This follows by writing
$x=pk$ and applying covariance before and after twisting. A smooth dual
test of the fixed inducing space remains smooth on every twist. For
that test and any $g$, the proof compares the Weyl integral at $g$ with
the common-Levi integral at $w^{-1}g$. On a representative $u$ in the
radical of $Q$, the equality uses
$w^{-1}(wuw^{-1})g=u(w^{-1}g)$. Measure transport then identifies the
scalar integrals. Multiplying by the matched factors gives equality on
the overlap.

The difference of the two meromorphic coefficients has infinite order
there, hence also at zero. The regular common-Levi coefficient times
$\kappa$ supplies the punctured limit. The value clause of `Normalized`
identifies this limit with the Weyl coefficient at zero. Smooth dual
tests separate vectors by compact open subgroups of the closed Levi.

`MatchesArthur.packetValue` uses the two induced identifications in
`LeviCoordinates`. It assumes that the packet operator at the identity
is given by the same left translation formula for $B$ in product
coordinates. Equivariance applied to a right translate gives this formula
at every $g$. The comparison above then gives the required value of
$R(0)$ in packet coordinates, in particular on the compact subgroup.
The packet operator's formula and common-Levi regularity are inputs.
There is no separate continuation hypothesis for the packet operator.
