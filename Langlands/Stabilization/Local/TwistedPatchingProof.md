# Patching the twisted defect on stable fibres

`twistedPatching` proves [TwistedPatchingStatement](TwistedPatching.md)
under its local hypotheses. These include stable class coordinates,
expansions at every Levi parameter, both induction hypotheses and a
comparison map $\theta$ satisfying the exterior identity.

In `stable_domain`, suppose the triplet is special. The semisimple fibre
through each element of `thetaF` consists of its geometric conjugates
among semisimple points, by the classifying property of the ambient
parameter. The support hypothesis thus identifies the test condition
with `Admissible`. For every other triplet the exceptional set is empty
and the condition is vacuous.

## A compact correction

Fix an admissible test $f$ and put
$D(d)=I^{\mathcal E}(d,f)-I(d,f)$. Write $p$ for the Levi parameter map,
$h$ for the height on parameters and $s_y$ for ordinary Shalika projection
at $y$. For each $y$, `regular_germs` chooses the corresponding pair of
expansions and uses the germ hypothesis. The equisingular inclusion
allows restriction to the common regular span. On this span near $y$,
there is a compact Levi class $\varphi_y$ with

$$
D(d)=D(s_y d)=d(\varphi_y).
$$

Let $\delta_i$ be the normalized compact evaluation and $\widehat\delta_i$
the almost compact evaluation at the same index. In `glue_regular` the
values to patch are

$$
b_i=D(\delta_i)-\widehat\delta_i(\theta f)
$$

on the common regular indices. By `eval_supported`, an evaluation belongs
to the supported subspace over any parameter set containing its label.
Thus the neighbourhood criterion for `nearClasses` gives an open
neighbourhood of $y$ on which the displayed germ identity holds for these
evaluations. Shrink the neighbourhood so that height is constant.
Writing $x_a$ for the compact component of an almost compact class $x$
at height $a$, the local class $\varphi_y-(\theta f)_{h(y)}$ represents
$b_i$ there. The exterior hypothesis confines the nonzero values to a
compact set of parameters. `OrbitParameter.glue` now gives one compact
class representing all $b_i$.

The compact inclusion preserves evaluations by `compact_eval`. Hence the
prescribed regular row is in the image of `Epsilon.values`. Detection at
each fibre and the general detection hypothesis make this map injective,
so its linear left inverse gives the unique class $x=\epsilon(f)$ with
those regular values. Separation of the compact orbital quotient also
makes the compact inclusion injective. Applying its linear left inverse
to $\epsilon(f)-\theta f$ chooses the compact correction linearly in $f$.
`Epsilon.representatives` supplies linear almost compact representatives
with a compact open subgroup of bi-invariance for each test.

## Passing from the regular span to the fibre

In `fibre_formula` fix $y$ and put $u=x_{h(y)}$. Intersect the germ
condition for $D$ on the common regular span with the ordinary Shalika
condition $(s_y d)(u)=d(u)$. Local constancy of height gives a regular
neighbourhood on which $h(p(i))=h(y)$. Twisted detection gives a single
finite set $P$ of common regular indices in that neighbourhood. Its
entire span lies in the intersection of the two conditions and projects
onto the distributions over the fibre.

For $i\in P$, evaluation at the chosen height gives
$\delta_i(u)=\widehat\delta_i(x)=D(\delta_i)$. The two linear forms agree
on the whole span. Given any $\tau$ over the fibre, take $d$ in the span
with $s_y d=\tau$. The two germ identities give

$$
\tau(u)=(s_y d)(u)=d(u)=D(d)=D(s_y d)=D(\tau).
$$

Finally, `extend_fibres` uses induction on the sum of the local duals.
On each summand any compatible evaluation is evaluation on that fibre's
height component. The support hypothesis identifies the sum with the
geometric distributions. The general evaluation hypothesis gives finite
support of the component functionals and expresses the resulting value
as their sum over heights. This yields the defect for every geometric
distribution.
