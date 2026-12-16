# Verdier duality for a lisse sheaf on a smooth scheme

`Langlands.Geometry.Perverse.lisseSingle` places a locally free pro-étale
module $M$ over the condensed algebraic closure of $\mathbf Q_\ell$ in degree
zero of `Db`. Write $B$ for this object and $D$ for its Verdier dual, the
internal Hom into $\omega_X=a_X^!\mathbf{\overline Q}_\ell$.

`LisseVerdierDualStatement` concerns a separated finite type scheme $X$
smooth of relative dimension $d$ over a field of positive characteristic
prime to $\ell$. It states that the underlying derived object of $D$ is
isomorphic to a module placed in degree $-2d$. For each bounded constructible
$A$ it also asserts existence of a bijection
$$
\operatorname{Hom}(A,B)\simeq\operatorname{Hom}(D\otimes A,\omega_X).
$$
No choice of bijections or naturality data is included.

This is a derived auxiliary statement for the middle support bounds. The
degree comes from the smooth purity shift $[2d]$ and the fact that a locally
free sheaf has a dual in degree zero. The Hom comparison is motivated by
constructible biduality followed by tensor–Hom adjunction. The conventions
are those of `WeilConjectures.PoincareDuality.Verdier` and
`WeilConjectures.TraceFormula.DualizingSmooth`.
