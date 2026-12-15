# Regular split Cartan values for prescribed jets

C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 2.1 on p. 18 and the end of §16.6.1 and
§16.6.2 on pp. 168–169, is the source of the prescription. The retained
PDF `halleck-dube-2611-26750-v1` has SHA-256
`c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.
At infinity one chooses a rational $G$-regular Cartan value $t_\infty$
over the constant field $k_v$ and takes its Chevalley image for $M'$.
The support points of $D$ can be chosen split with large residue fields.
There one also wants regular values. A trivialization of the twisting
line at each point gives ordinary Cartan coordinates. Changing that
trivialization multiplies every root value by a common nonzero scalar.

The two statements in `Langlands.Endoscopy.Weighted` give elementary
sufficient conditions for these choices. The bounds and the small-field
test are derived here from linear algebra and the split root coordinates.

## Avoidance and the root count

`FiniteFieldAvoidanceStatement` concerns a finite-dimensional space $V$
over a finite field $k$ of order $q$ and a finite family of nonzero
linear forms $f_i$ indexed by $I$. If $|I|<q$, some $v\in V$ satisfies
$f_i(v)\ne 0$ for every $i$. Indeed, each nonzero form maps onto $k$,
so its kernel has $|V|/q$ elements. The union has at most
$|I||V|/q<|V|$ elements. Repetitions are allowed. For an empty family
even the zero vector works.

For `RegularSplitCartanStatement`, take an integral `RootDatum I X Y`
with finite root index $I$ and finite free character and cocharacter
lattices $X,Y$. `SplitCartan k Y` is $k\otimes_{\mathbf Z}Y$.
`rootDifferential` composes the integral linear form `P.root' i` with
$\mathbf Z\to k$ and extends scalars, giving

$$d\alpha_i(a\otimes y)=a\langle\alpha_i,y\rangle.$$

`IsRegularSplitCartan` requires all of these values on the given vector
to be nonzero, using the ambient roots even when prescribing a value for
an endoscopic Levi. The identity `P.root_coroot_two` gives
$d\alpha_i(1\otimes\alpha_i^\vee)=2$, so `NeZero (2 : k)` suffices
for each differential to be nonzero, independently of the field size.
This first conclusion also makes sense over infinite fields. For finite
$k$ of odd characteristic, the second conclusion gives a regular vector
as soon as $q>|I|$, by avoidance. Counting all roots may count the same
hyperplane several times. The displayed bound needs no choice of signs
or test for coincident kernels after reduction.

The datum is fixed before quantifying over $k$. Each finite residue
extension can be substituted directly, even if the constant field is
too small. If $|k_v|>|I|$ in odd characteristic, the inequality persists
over every finite extension. In particular $p>\max(2,|I|)$ suffices in
characteristic $p$, independently of the jet order. The two general
statements are given here without Lean proofs.

## The split plane in type $C_2$

On the diagonal torus $\operatorname{diag}(a,b,a^{-1},b^{-1})$ of
$\mathrm{Sp}_4$, the root characters up to inversion are $a^2,b^2,ab,a/b$.
Indeed, the symmetric off-diagonal block in the symplectic Lie algebra
has weights $a^2,ab,b^2$, and the upper-left block has off-diagonal
weights $a/b,b/a$. The opposite symmetric block supplies the inverse
weights. Thus `cTwoForms` uses $2x,2y,x+y,x-y$. The Weyl group acts by
independent sign changes and permutation of the two coordinates, giving
order $2^2\cdot 2!=8$. In this split example the torus monodromy is trivial.

The Lean `example` checks `CTwoObstruction` by splitting product
quantifiers and deciding the finite assertions over `ZMod 3`. It checks
$3\nmid 8$, a nonzero value for each of the four forms, and the absence
of a single vector with all four values nonzero. In fact $x,y$ would
both have to be nonzero, forcing $x=y$ or $x=-y$ in $\mathbf F_3$.
The identification with the group and the Weyl order calculation above
explain the numerical test. The Lean calculation uses the four explicit
forms and the integer eight.

Thus Definition 2.1 alone need not supply the prescribed split point at
infinity. A point over a larger field does not give a rational one over
the original field. This observation concerns only the split values in
§16.6.2. It makes no assertion about the auxiliary elliptic torus, global
interpolation or the validity of the weighted fundamental lemma.
