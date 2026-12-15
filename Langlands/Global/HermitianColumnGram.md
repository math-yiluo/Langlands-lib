# Finiteness of skew-Hermitian column pairings

The pairing `skewColumnPair` is
$$[x,y]=\sigma(x_1)y_2-\sigma(x_2)y_1.$$
It commutes with scalar extension and is preserved by `columnDeformation`
for $t>0$ and symmetric shear parameter $z$. In the expansion the two
terms with $z$ cancel and the dilation factors multiply to one.

`HasFiniteColumnGram` asks for a compact set of real columns, a compact
set of finite adelic columns and a finite set of rational pairing values.
For each such $t,z$, one must find independent rational columns $x,y$ and
$s\geq1$ whose finite images lie in the second set, with $sg_{t,z}x$ and
$s^{-1}g_{t,z}y$ in the first. The third set must contain $[x,x]$ and
$[x,y]$. When $[x,x]\ne0$ it must also contain $[y,y]$ and the scale must
be one.

`hasFiniteColumnGram` derives this for a simple rational algebra of finite
dimension with every nonzero element invertible. Use `exists_short_columns`
in a fixed basis. A compact open additive subgroup containing the finite
images of the basis contains all integral coordinates. At infinity the scaled
columns lie in one closed ball, as does the unscaled first column.
The mixed pairing is unchanged by reciprocal scaling. Continuity of the
pairing and `finite_rational_levels` thus give finite sets of possible first
and mixed pairings.

For $a=[x,x]\ne0$, the scaled self-pairing is $s^2a$. Its norm divided by
$\|a\|$ lies in a fixed bounded set, since there are finitely many possible
values of $a$. This bounds $s$ and allows a larger fixed ball to contain
both unscaled columns. Take scale one in this case and apply the same
finiteness argument to the second self-pairing in the larger ball.
