# Tame Laurent extensions in one parameter

Write $R=K[[t]]$, $F=K((t))$ and $e=[L:F]$. The second copy of the
series ring uses parameter $u$. The explicit $R$-algebra structure on $L$
is the restriction of its $F$-algebra structure, as expressed by the scalar
tower. It can always be supplied by `Algebra.compHom L (algebraMap R F)`.

## Field and normalization

`CoordinatesStatement K L he` asserts the existence of `Coordinates K L`
for a finite field extension with $K$ algebraically closed and $e$ nonzero
in $K$. In characteristic $p>0$ this is precisely the degree condition
$p\nmid e$. It already implies separability since any nontrivial
inseparable degree would be a multiple of $p$. The formulation also covers
characteristic zero. No finiteness of the residue field is required.

* `u`, `pow_eq` and `adjoin_eq` give $u^e=t$ and $F(u)=L$.
* `fieldEquiv` identifies $L$ with $K((u))$, taking this root to the
  variable. On $R$, `base_map` is `PowerSeries.expand e`, the substitution
  $t\mapsto u^e$ fixing $K$. This determines the map on all of $F$ by
  passage to fractions.
* `integerEquiv` identifies the actual integral closure of $R$ in $L$ with
  $K[[u]]$. `integer_map` says that its inclusion into $K((u))$ agrees
  with `fieldEquiv` on each integral element. The $R$-basis `basis` is
  indexed by $0\le i<e$, and `basis_val` identifies its values in $L$
  with $u^i$.

## Galois action and products

For any such coordinates, `GeneratorStatement c ζ hζ` uses only the
primitivity of $\zeta\in K$ of order $e$ in addition to the coordinate
data and the finite field extension. It asserts that $L/F$ is Galois and
there is an automorphism $\sigma$ satisfying `IsGenerator`. Its order is
$e$, every automorphism is a nonnegative power of it, and
$\sigma(u)=\zeta u$. On integral elements the coefficient of degree $n$
is multiplied by $\zeta^n$. This gives the substitution on all Laurent
series by taking fractions. `AmbientGeneratorStatement` also supplies
coordinates and an automorphism of the specified separable closure over
$F$ restricting to this generator on the given intermediate field. This
is a finite-level assertion for each primitive root. It makes no choice
compatible across degrees.

`IntegralClosurePiStatement` isolates the ring calculation. Over any
commutative base ring the integral closure in a finite product of
commutative algebras is isomorphic, as a base algebra, to the product of
the individual integral closures by the usual projections.

`ProductNormalizationStatement` chooses coordinates for a finite family
of such fields, with the degree condition imposed separately on every
factor. It identifies the integral closure of $R$ in the product with a
product of copies of $K[[u]]$. The equality in each fraction field fixes
the identification component by component. Finiteness allows the monic
relations of the components to be multiplied into one relation for the
tuple.

## Sources and scope

Goresky, Kottwitz and MacPherson, *Codimensions of root valuation strata*,
arXiv math/0601197v1, §§4.1–4.2, p. 6
(`gkm-root-valuation-strata-math-0601197v1`, SHA-256
`6510e4a518d897b1e1018bc21791b3f467ecfc9b35249103c1fd9a05892e812b`),
describe the cyclic field $F_l$, its parameter, the positive sign in the
rotation and its valuation ring. Here the finite extension is given
abstractly. The coordinates express its identification with that model.
Grouping power series by exponent modulo $e$ gives the indicated basis,
and restriction from a separable closure to a finite Galois extension
explains the lift.

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), (3.7.3)–(3.7.4) on p. 47, the normalization preceding
Proposition 3.8.2 on p. 49 and §5.7 on p. 102
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
use tame monodromy and normalization over a geometric disc. The product
statement is the ring calculation for a split product of field factors.
The statements here do not identify a cameral cover, compute its
monodromy or assert a result about a Néron model.
