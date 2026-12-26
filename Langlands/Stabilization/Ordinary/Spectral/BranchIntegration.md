# Recovering inducing weights from integrals on proper axes

Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12),
and §10, pp. 144–146, Proposition 10.7 and Corollary 10.8, motivate
the passage from an identity of distributions to a pointwise comparison.
The result here applies to a continuous family $A$ on the ordinary
inducing parameters of a unitary expansion $E$. It gives sufficient
conditions for recovering its proper coefficient.

## Integrals and measurability

For an ordinary test $f$, `sumBranches` is
\[
 \sum_{M<G} \frac{|W_0^M|}{|W_0^G|}
 \sum_{\rho\in\Pi_{\rm disc}(M)}
 \int A_M(\rho,\xi)\,
 f_G\big((\rho_\xi)^G\big)\,d\xi .
\]
The notation suppresses the fixed level, central character and radius.
`branchTerm` uses the full multiset of constituents in the induced
trace and the given axis Haar measure. `AbsoluteBranches` asks for
integrability on each axis and summability of the integrals of norms
over the discrete classes for each proper Levi.

`density` multiplies the **full** transpose coefficient of $A$ by
the ordinary trace. Under generic Weyl comparison for $A$ on the
proper axes, `pullback` identifies this product along the branch
almost everywhere with `branchTerm`. This uses the Weyl quotient
cardinality cancelling the weight and the almost everywhere singleton
induction property.

Integrability of that pullback suffices for integrability on each
branch pushforward. The measurable descent step requires care since
the branch may be many-to-one. `ScalarLocalization.descend` treats
an almost everywhere measurable map $p$ between standard Borel spaces
with s-finite source measure and a complex function $g$ whose pullback
is almost everywhere measurable. Apply `image_full` to the map
$y\mapsto(p(y),g(p(y)))$. On the resulting measurable subset of the
graph the first projection is injective, hence a measurable embedding
by Lusin–Souslin. Extend the second coordinate along this embedding.
The extension agrees with $g$ almost everywhere for the pushforward.
`integrable_image` now follows from change of variables.

Assuming the ambient unitary classes are standard Borel, the
axis coordinates in `RegularParameters` supply the other standard
Borel and finiteness hypotheses. The norm integrals transfer under
the same pushforwards. `integrate_branches` sums first over the
discrete classes and then over the finitely many proper Levis,
obtaining integrability of `density` for the proper measure of
(3.11) and identifying its integral with `sumBranches`.

## Pointwise conclusions

Suppose these absolutely convergent expressions agree with the
ordinary induced term for every test. Given test localization,
`coefficients_ae` gives equality of the full coefficients almost
everywhere on each proper induced measure, using positivity and
finiteness of the Weyl factors. `weight_from_branches` pulls the
equality back to a chosen axis and applies both generic restriction
formulas. If the ordinary weight is continuous on this axis, full
support of Haar measure gives equality of the weights at every twist.

`recover_branches` uses `SeparationOnOrbits` to obtain localization,
and fibre models and finite profiles on proper Levis to obtain
continuity of all ordinary proper weights. It compares the transpose
sums over proper occurrences after recovering those weights. At a
discrete class finiteness of the ordinary occurrence set follows from
the expansion's diagonal regularity, so the diagonal can be subtracted
from the full sum. Elsewhere every occurrence is proper. Thus the
proper coefficient of $A$ equals the ordinary coefficient minus its
diagonal everywhere. This argument needs no separate assumption on
nontriviality of proper twist spaces.

`restore_discrete` adds back any diagonal family matching the ordinary
global fibre by extension by zero. The comparison presupposes the
ordinary parameter space, generic Weyl comparison and the stated
distributional identity. Its application to endoscopic coefficients
still requires a construction relating their parameters, weights
and discrete terms to these hypotheses.
