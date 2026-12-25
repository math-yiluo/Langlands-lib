# The pinning prescription on a regular fibre of the difference cover

The module `Langlands.Endoscopy.Cover.RootPinningProof` proves
`RootPinningStatement` (module `Langlands.Endoscopy.Cover.RootPinning`) as
the theorem `rootPinning`. Like the statement, the proof takes
`ComparisonRootsStatement`, `DifferenceCoverStatement` and
`VerticalCharacterStatement` as premises and uses nothing else about the
cover. It is a fibrewise calculation for Kaletha, *Covers of reductive
groups and functoriality*, §4.1 and the proof of Proposition 4.5.1; the
Lean route below is the one implemented.

## The change law from symmetric coordinates

The private lemma `signVariation` compares two root tuples $x,y$ at the same
point whose coordinate differences on the symmetric roots are the
$a$-data $a$ and $b$. At a representative $\alpha$ of a symmetric orbit,
both ratios $y_\alpha/y_{-\alpha}$ and $x_\alpha/x_{-\alpha}$ equal the root
value at the point, and cross multiplication gives
$$
\frac{y_\alpha}{x_\alpha}
 =\frac{y_\alpha-y_{-\alpha}}{x_\alpha-x_{-\alpha}}
 =\frac{b_\alpha}{a_\alpha}.
$$
The ratio $b_\alpha/a_\alpha$ lies in $F_{\pm\alpha}^\times$, the units
fixed by every automorphism sending $\alpha$ to $\pm\alpha$
(`pmRootFieldUnits`): Galois equivariance of $a$ and $b$ handles the
automorphisms fixing $\alpha$, and $a_{-\alpha}=-a_\alpha$,
$b_{-\alpha}=-b_\alpha$ make the two minus signs cancel for those sending
$\alpha$ to $-\alpha$. The quadratic condition on χ-data then identifies
$\chi_\alpha(b_\alpha/a_\alpha)$ with the norm sign of $b_\alpha/a_\alpha$
(`IsRootNorm`), which is $\pm1$ and hence its own inverse. Taking the
product over orbits, with the asymmetric factors of `tupleSign` equal to one
by definition, gives
$$
\operatorname{tupleSign}(y,x)=\operatorname{aDataChangeFactor}(\chi,a,b)^{-1}.
$$

## Construction of the prescription

`rootPinning` uses only the algebraic conclusions of
`DifferenceCoverStatement`: it instantiates the field topologies over which
that statement quantifies by the discrete topologies, since the conclusions
used here do not involve them. That statement gives a root tuple $x$ at $\delta$ with
coordinate differences $a$, and for every root tuple $y$ at $\delta$ a unique
tuple lift $q$, lying over $\delta$, at which the orbit product of the
restricted χ-data is $\operatorname{tupleChi}(y)$. Let $p$ be the tuple lift
of $x$ and let $\theta$ be the unique algebraic χ-character from
`VerticalCharacterStatement`. Since $\theta$ evaluates on the cover element
of $(1,q)$ to the orbit product, $\theta$ takes the value
$\operatorname{tupleChi}(y)$ there.

Put $r=\operatorname{tupleChi}(x)$. By `ComparisonRootsStatement`,
$\Delta_{II}(a,\chi,\gamma_H)=r$, and the same holds for every root tuple
whose coordinate differences agree with $a$ on the symmetric roots only.
Hence all such tuples have the same value $r$. Define
$$
P(z)=\theta(z)\,r^{-1}v^{-1}\quad\text{if } z \text{ lies over } \delta,
\qquad P(z)=0 \text{ otherwise}.
$$

- *Genuineness.* Multiplication by a central sign preserves the projection,
  and $\theta$ is genuine.
- *Support.* $P$ vanishes off the fibre by definition.
- *Values.* At the tuple lift of a root tuple with symmetric differences
  $a$, the value is $r\,r^{-1}v^{-1}=v^{-1}$.

*Uniqueness.* By `VerticalCharacterStatement`, any two points over $\delta$
differ by a unique central sign. Hence a genuine function supported on the
fibre is determined by its value at the lift of $x$, where every function
satisfying `HasRootPinning` takes the value $v^{-1}$.

## The change criterion and the product

Let $b$ be other $a$-data and $y$ a root tuple at $\delta$ with symmetric
differences $b$. By the quotient formula of `ComparisonRootsStatement`
and `signVariation`,
$$
\operatorname{tupleChi}(y)/r=\operatorname{tupleSign}(y,x)
=\operatorname{aDataChangeFactor}(\chi,a,b)^{-1},
$$
so $P$ takes the value $\bigl(v\cdot\operatorname{aDataChangeFactor}(\chi,a,b)\bigr)^{-1}$
at the lift of $y$. Thus $P$ satisfies the prescription for $b$ with
$w=v\cdot\operatorname{aDataChangeFactor}(\chi,a,b)$. Conversely,
`DifferenceCoverStatement` gives one root tuple for $b$; evaluating at its
lift shows that $w^{-1}$ equals this value, so $w$ is forced.

Finally, for any algebraic χ-character, which equals $\theta$ by
uniqueness, and any $z$ over $\delta$, $P(z)$ is a unit and
$P(z)^{-1}\theta(z)=v\,r=v\,\Delta_{II}(a,\chi,\gamma_H)$ by cancelling
units.
