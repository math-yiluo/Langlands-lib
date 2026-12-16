# Pulling the affine elliptic test back along tame powers

`kpAffinePowerTest_properties` proves `KPAffinePowerTestStatement`. Suppose a
characteristic zero nonarchimedean local field $F$ contains a primitive $n$-th
root of unity and $n$ is nonzero in the residue field $k$. For the choices of
uniformizer, nontrivial additive character and nontrivial multiplicative
character $\chi$ in `KPAffineEllipticTest`, let $f$ be the resulting affine test
in rank $d=m+1$. The function $x\mapsto f(x^n)$ is Schwartz–Bruhat, takes the
value $1$, satisfies `IsGLSupercuspForm` and has vanishing nonelliptic orbital
integrals. If $f(x^n)\ne0$, then $x$ and $x^n$ are regular elliptic and the
orbital integral of the pullback at $x$ is nonzero for every compatible choice
of measures in the statement.

## Scalar translates

The construction combines `kpAffineTamePower` with the elliptic power fibre
lemma `EllipticStar.eq_scalar_mul_of_pow_eq`. Define `kpAffinePowerTest` by
$$
\chi^{-1}(n^d)\sum_{a\in\mu_n(F)} f(ax).
$$
At most one $ax$ lies in the Iwahori radical $I^+$, since these matrices have
the same $n$-th power and the power map is injective there. If such a translate
exists, the coordinate product satisfies $D(x^n)=n^d D(ax)$ and this gives the
desired identity. If $f(x^n)\ne0$, then $x^n$ is regular elliptic. Its root
$x$ is regular semisimple and commutes with it, hence is regular elliptic.
Surjectivity of the power map on $I^+$ gives a root there, necessarily of the
form $ax$ by the elliptic power fibre lemma. This accounts for all points.

The sum inherits vanishing constant terms from the individual translates.
Surjectivity on $I^+$ gives a point of value $1$. Elliptic support gives the
orbital vanishing. On a conjugacy class meeting the nonzero set, the nonzero
values coincide by `coordProd_conj` applied to the powered matrices. The
orbital integral is the common nonzero value times the orbital integral of
the indicator of the nonzero set, which is positive by `orbitalIntegralPositivity`.
