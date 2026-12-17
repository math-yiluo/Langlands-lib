# Restricted twisted trace comparison for a generic composite datum

For one of the two globalizations in the proof of [AGIKMS, Lemma E.3.1,
pp. 198–199], the desired intermediate result is an equality on **every**
pure tuple of available tests, before cancelling any exceptional finite
place. There are two conditional statements in
`Langlands.Endoscopy.Real.RestrictedTrace`.

* `RestrictedComparisonStatement` compares a twisted character with the
  pullback of a stable character on tests that kill competing simple
  transfers. The stable character is determined on the product group by
  the characters of its two factors.
* `ProductExtractionStatement` extends this comparison to
  `LocalFormFamily.ProductIdentity` using a separating tuple and real
  proportionality with unspecified multipliers.

These are derived statements. The module proves the final conditional
example, leaving the two general statements as propositions. In particular
it does not construct a globalization or prove a trace formula. The data
below specify which objects and independent results an application needs.

## Family and local constraints

`Setting` fixes a totally real base $K$ of degree $d>1$ under `Membership`.
In the Arthur case identify the degree-one extension $E$ with $K$ and use
the identity involution. In the Mok case use a totally imaginary quadratic
extension with its nontrivial involution. This specializes the unitary
case to fields nonsplit at all real places. The standard degree is $N$.
Use `Parameter.GlobalGL` with cuspidal classes over $E$ and the appropriate
dual (conjugate dual for Mok). Use the archimedean component maps over
$\mathbb R$ or $\mathbb C$ respectively, choosing a place above each base
place and using the corresponding Weil group for `W`.

`Lift` must range over all relevant pairs of an elliptic datum and a
parameter for it, keeping track of the lift even when standard images
coincide. Include the provisional simple pairs on which selection is to
be tested. `Datum` and `Local v` index the respective global and local
data up to the equivalence of the source, including the embedding data.
`standard` takes the standard image with the embedding twists included.
`shape` and `localShape` record dual group type at this degree, keeping
both positive factor degrees for a product. A **simple datum** has a single
factor. A **simple parameter** has one block. These conditions have
different meanings.

Write $t_0$ for `seed`, the standard image of `chosen`. `Generated` is
the support condition on a multiset $t$ equivalent to
$$
 t=\bigoplus_{b\in\operatorname{supp}(t_0)} n_b b,\qquad n_b\geq 0.
$$
This is [Arthur, (6.6.2)] and [Mok, (7.7.1)] in the generic situation.
Even the empty sum is allowed before taking the graded piece. Each block
of the seed has trivial Arthur $\mathrm{SL}_2$, is individually self-dual
in the indicated sense and occurs once. `Membership.bound` requires
its degree to be strictly less than $N$, hence satisfies the bound
$\leq N$ on simple generators. The semigroup has unbounded total degree.
`InFamily` tests exactly its degree-$N$ piece on the standard image of
each lift. The chosen parameter is nonsimple, square-integrable, split
into `left` and `right` on a product datum and locally square-integrable
at every real place. The positive degrees of these two parts add to $N$.

For the following tests take `centralizer` to be the parameter centralizer
modulo $Z(\widehat G)^\Gamma$. For a lift use the square-integrable
criterion `Elliptic` on the standard sum (distinct self-dual blocks), and
the discrete criterion that the **centre** of the normalized global
centralizer be finite. See [Arthur, §1.4, (1.4.6–7), (1.4.12), §4.1,
(4.1.10), (4.1.13)] and [Mok, Definition 2.4.7, (5.1.15)]. In a local
`Fibre` take `Param` to range over $\Psi^+$, allowing unbounded Weil
image. `represents` compares the standard image under the specified
embedding to the class of the direct sum in `atInfinity`, obtained with
`GlobalGL.localize`. This comparison must allow decomposition of local
blocks. `Plus` tests membership in the image and `Square` requires a
representative with bounded Weil image and finite normalized centralizer.
The parameter spaces, comparison of classes and centralizers are supplied
data. Their identification with these objects is necessary for application.

`ArchTests` takes a nonempty finite set $V$ of archimedean places and
requires nonsplitting there for Mok. It expresses [Arthur, Assumption
5.4.1, p. 285] and [Mok, Assumption 6.4.1, p. 178] as follows.

1. For every simple member on a simple datum and **every** $v\in V$,
   the localized standard sum lies in the square-integrable image for
   that datum at $v$. For Arthur, `selected` designates the provisional
   subsets of (5.1.5–6). `Membership` requires nonzero stable discrete
   distribution for selected pairs and coverage of all simple standard
   sums in this degree. For Mok use the sharp set defined by nonvanishing
   itself [Remark 6.1.2]. With the strict generator bound there are no
   degree-$N$ singletons in this family.
2. For every square-integrable, nonsimple family member on **any**
   elliptic datum, there is **one** $v\in V$ at which the localized
   standard sum is outside the $\Psi^+$ image of **every** competing
   simple local datum. Arthur compares the dual group with $\widehat G$.
   Mok compares the local datum with $G_v$ as a datum. For the chosen
   product all simple data compete.
3. For every discrete family member outside the square-integrable set,
   on any elliptic datum, there is a $v\in V$ such that for all
   $x\in\mathcal S_\psi$ mapping to $1$ under
   $\mathcal S_\psi\to\mathcal S_{\psi_v}\to R_{\psi_v}$, the image
   of $x$ in the **global** $R_\psi$ is not regular. Supply these
   component groups, quotient maps, localization and torus action in
   `RDiagram`. Regularity means that the fixed subgroup on the torus
   is finite, using the Borel lift on a maximal torus of the connected
   normalized centralizer [Arthur, §4.2, (4.2.3)].

The superscripts in the second and third tests denote complements
[Arthur, §5.2, p. 262]. These are family hypotheses separate from all
test-function normalizations. Only the second test for the chosen lift
is needed to get the separating place in this restricted comparison.

## The global comparison

Take `ComparisonData.X` to be the twisted Hecke space and `Y` the
stable test space of the product, using stable orbital-integral quotients
and the prescribed outer invariance. Give the spaces their test-function
topologies. On the generic global general linear representation, `Twisted`
uses a pinned action restricting on rational points to
`Langlands.Endoscopy.glTwist` with the indicated field involution.
Supply the pinned upper unipotent subgroup, its invariant generic
character from a compatible global additive character, and a nonzero
Whittaker functional. `WhittakerTwist` intertwines the action and fixes
this functional [AGIKMS, §1.4]. `traceWith` must evaluate the trace of
the integrated test operator composed with the indicated intertwiner.
`twisted` uses this trace at `W.op`.

Independently, take `Transfer.assemble` to implement geometric transfer
on matching regular pairs for the given measures and Whittaker data.
`artin` supplies the factor
$$
 \Delta_A=\epsilon (\Delta_{I,\mathrm{new}}\Delta_{III})^{-1}
                      \Delta_{II}\Delta_{IV}
$$
with the Artin epsilon factor and the Artin pairing conventions of
[AGIKMS, F.7]. Use this prescription for every datum. The trace evaluator,
adelic action beyond its rational restriction, transfer components and
assembly are inputs. The equations in Lean do not construct them.

Write $T$ for the twisted character, $\tau$ for transfer to $G$, and $B$
for `stable`. `StableModel` supplies the continuous stable product
character $B(l\boxtimes r)=B_1(l)B_2(r)$ from the two smaller factors.
It requires continuity of the stable discrete form and that exterior
products determine continuous linear forms, as would follow from dense
linear span. Thus one can compare forms even on transfers that need
not be single exterior products.

Here are the independent inputs to the reduction at the chosen standard
parameter, following [Arthur, pp. 287–289, (5.4.2–6)] and [Mok,
pp. 179–182, (6.4.3–15)].

* `Expansion` gives stabilized and spectral expressions for the same
  invariant discrete distribution $I$. With $S_H$ the stable discrete
  distribution and $\iota_H$ the stabilization coefficient, they read
  $$
    I(f)-\iota_G S_G(\tau f)
      =\sum_{H\ne G}\iota_H S_H(\tau_H f),\qquad I(f)=cT(f).
  $$
  The first is a `HasSum` over all other elliptic data. The second needs
  an independent twisted spectral calculation, including the global
  intertwining coefficient. Also supply the product decomposition of
  $S_G$ on exterior products and the coefficient computation
  $c=\iota_G w_1 w_2\ne 0$. For Arthur the ratio $c/\iota_G$ is
  $m(\psi)/|\mathcal S_\psi|$, the product of the two generic factor
  weights [p. 289]. For Mok with $r$ constituents, $c=2^{-r}$ and
  $\iota_G=1/4$ [§6.4, (6.4.6), (6.4.12)]. These are spectral and
  component-group coefficients fixed independently of local comparisons.
* `SmallerDegree` uses the stable multiplicity formulas $S_i=w_i B_i$
  for the two factors and vanishing of $S_H$ for other product data.
  For the latter one needs the smaller-factor spectral support result
  and uniqueness of the elliptic source [Arthur, p. 288]. `Membership`
  provides the strict decreases for the two chosen degrees and both
  factor degrees of **each** competing product. No such vanishing or
  multiplicity formula is assumed for competing simple groups of degree
  $N$.

`Comparison` asserts a separating place, continuity, the product law,
uniqueness among continuous forms satisfying that law, and
$$
 T(f)=B(\tau f)\qquad\text{if }\tau_H f=0
             \text{ for every other simple datum }H.
$$
Indeed on this subspace (`Isolates`) all competing summands vanish.
Determination by products gives $S_G=w_1 w_2 B$ and uniqueness of $B$,
so the comparison reduces to cancelling $c$. This is the composite
part of [Arthur, Assumption 5.1.1, Lemma 5.4.2] or [Mok, Hypothesis
6.1.1(a), Lemma 6.4.2] with **restricted pullback**. It requires no
surjectivity of transfer and says nothing about assigning a datum to
every simple parameter in Mok's Hypothesis 6.1.1(b).

## From separating tests to all available tuples

`Places.real` identifies `none` with the distinguished real place and
`some a` with every other real place exactly once. `S` indexes distinct
retained finite places via `retained`, with all remaining finite places
in `Away`. Use the actual available local test spaces for `F`. For
example `LocalFormPair.ofTransfer` takes the twisted test space as common
domain and precomposes the stable form with local transfer. At infinity
one must use the Hecke spaces or images on which the inputs hold. A claim
on a larger smooth space would require a separate extension argument.

`PureTests` supplies the twisted tensor and the corresponding stable
tensor for independent real tests $b=(x,y)$ and retained finite tests
$z$, with a family of away tests differing from the spherical units at
only finitely many places. The statements use the units themselves.
In `Normalized` and `Factorization` one must verify the following.

* The retained set covers every exception. At each omitted place the
  spherical test has twisted value one and its transferred stable value
  is one. Hence both `finprod` factors have empty multiplicative support.
* The two ratios of global to product integration measures are one.
  Supply these ratios for the actual Haar measures including transport
  to the twisted coset, with compatible measures in transfer. Supply
  `tensorOp` on the global realization from the tensor product of local
  Whittaker-normalized operators using the spherical reference vectors,
  and check that it equals the globally normalized operator. The
  interpretation of the ratios and the construction of this operator
  are external. Neither may be adjusted to force equality.
* Transfer takes each twisted tensor to the specified stable tensor.
  Independently the trace with `tensorOp` and the stable character
  evaluated on their respective tensors factor into their own volumes,
  real products, retained finite products and away factors. This
  factorization by **places** is distinct from the product law on the
  two **group factors**.

Write $N(b),B(b)$ for the real products of the local twisted and
transferred stable values, and $N_f(z),B_f(z)$ for the retained finite
products. `Separation` is a further input for **each** place supplied
by the exclusion test. It asks for one tuple $b_0$ on the available
spaces with $N(b_0)\ne0$ whose tensor isolates for **all** $z$. This
requires an independent separation result of the kind used on
[Arthur, p. 287] or [Mok, pp. 179–180], for example by local
Paley–Wiener theory and geometric transfer at the excluding place,
nonvanishing at the remaining real places, and compatibility with
global transfers. Exclusion as a parameter condition alone does not
produce this test in Lean.

The restricted comparison now gives
$$
 N(b_0)N_f(z)=B(b_0)B_f(z).
$$
`CrossRelation` is the equality of cross products at two tests of a
single real pair. It follows by commutativity from proportionality
with **any** fixed scalar at that place [AGIKMS, E.2–E.3]. Multiplying
these relations gives $N(b)B(b_0)=N(b_0)B(b)$. Multiply the displayed
comparison by $N(b)$, use this relation and cancel only $N(b_0)$.
This yields $N(b)N_f(z)=B(b)B_f(z)$ for all $b,z$, including zeros.
No nonvanishing or local equality at a retained finite place enters
the extraction. The Lean example first applies the comparison and
then the extraction to `degreeTwoFamily` with $A=S=\mathrm{Unit}$.
It simplifies the singleton products, keeping the distinguished real,
auxiliary real and retained finite tests independent.

## Independence and scope

After [Arthur, (5.4.6), pp. 289–290] the passage from the special test
to variable archimedean tests appeals to the real Theorem 2.2.1(a).
Using its degree-$N$ instance here would assume the identity being
established. The assertion about variable $V$ on p. 288 also needs
independent justification. In [Mok, §6.4] the isolation in (6.4.3)
has fixed the $V$ and unramified tests. Combining it with (6.4.6) gives
(6.4.7) initially on that restricted range. Its use in (6.4.15) on
all tests needs an extension. The cross products above give the
extension needed for these pure tuples without a normalized local
identity at infinity.

For the application in [AGIKMS, Lemma E.3.1, Remark E.3.2] every input
must be established independently of the degree-$N$ real tempered
transfer identity and of the assertion that the product of its
unknown scalars is one. This applies also to globalization,
stabilization, any use of packet classification or multiplicity formulas,
normalizations, unramified calculations and any later finite local
comparisons. In particular [Arthur, Lemma 6.6.3] and [Mok, Proposition
7.7.1] cannot serve as black boxes here. The strict decreases above
allow induction on the smaller factors. The statement supplies no
construction of the parameters, trace truncation, global component
character, or cancellation of local scalars. Using the resulting two
product identities with `consecutiveLocalFormProducts` still requires
the common auxiliary parameter of [AGIKMS, (♭), p. 198], compatible
real identifications, the consecutive counts and local comparisons
with nonvanishing on the actual tests.

## References

* [AGIKMS] H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez
  and S. W. Shin, *Local intertwining relations and co-tempered
  A-packets of classical groups*, arXiv:2410.13504v3, §1.4 p. 18, Appendix E.2–3
  pp. 197–199 and F.7 p. 212.
* [Arthur] J. Arthur, *The Endoscopic Classification of Representations,
  Orthogonal and Symplectic Groups* (2013), §§1.4, 4.1–2, 5.1–2,
  5.4 pp. 285–290, 6.3 p. 321 and 6.6 pp. 355–358.
* [Mok] C. P. Mok, *Endoscopic Classification of Representations of
  Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §§2.4, 5.1,
  6.1 pp. 149–152, 6.4 pp. 178–182 and 7.7 pp. 213–214.
