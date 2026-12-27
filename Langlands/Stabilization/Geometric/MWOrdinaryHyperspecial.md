# Ordinary hyperspecial choices in the geometric distributions

`Langlands.Stabilization.MWOrdinaryHyperspecialStatement` gives a
conditional deduction of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VI.5.2(1), p. 694, in the ordinary
specialization of VI.5.5, p. 697
(`moeglin-waldspurger-2016-twisted-stabilization-2`). The target is
`Descent.GeometricCoefficients.System.HyperspecialStatement` itself.
For two quasi-split inner entries of the system with the same triplet
and test coordinates, assume their levels are conjugate under
\(G_{\rm AD}(F_v)\) at each finite place outside \(V\). For each common
semisimple stable class \(\mathcal O\) over \(F_V\) the conclusion is
equality of the two distributions \(SA^G(V,\mathcal O)\). `HEq` allows
the class and distribution types to depend on the entry. The recursion
defining `System.SA` uses the chosen lifts of stable test classes.

## Places and measures

The statement ranges over a number field \(F\), a finite set \(V\) and
a system \(S\) at \(V\). Its inputs include all infinite places in \(V\).
`Input.Ordinary` requires the identity twist, trivial dual twist and
trivial \(\mathbf a\), and identifies each hyperspecial space with the
underlying subgroup. `System.OrdinaryUnitInputs` requires this for every
inner entry and supplies a pair of ordinary problems. In MW
VI.1.1, p. 592, the ramified set includes the exclusions on the residue
characteristic. The requirement there that the levels be integral almost
everywhere motivates the explicit hypothesis that each related pair
agrees off some finite set \(E\) outside \(V\) (`Input.AgreeOutside`).

## Comparison at the original places

`OrdinaryPair` takes two ordinary problems at **the same original set**
\(V\), with a common quasi-split global group, central data and test
space. The ordinary group is the base group of the first triplet, which
is shared by the two entries. The bases may differ, with an explicit
bijection identifying the stable basis elements as distributions on
each part. In this application one takes trivial central data on the
original group and the specified central characters on the auxiliaries.

The ordinary `Part` uses geometric conjugacy of lifts. MW VI.5.1,
pp. 692–693, also requires the Galois discrepancy of a transporter
to lie in the stable centralizer. Consequently a geometric part can
contain several MW stable classes. For example, in split
\(\mathrm{PGL}_2\) over \(\mathbb Q\) the images of
\(\left(\begin{smallmatrix}0&d\\1&0\end{smallmatrix}\right)\)
for \(d=-1,2\) are geometrically conjugate. Their connected real
centralizers are respectively anisotropic and split tori. A stable
transporter would identify those tori over \(\mathbb R\), since its
discrepancy in the torus acts trivially on it.

For each common MW class \(\mathcal O\), `original` requires a finite
set \(P\) of geometric parts fixed before the tests are chosen. For
every equal pair of MW test classes \(f,g\) it requires one common
ordinary test \(t\), possibly depending on \(\mathcal O\), with
`RestrictionFromUnits` for each problem at \(V\). On each side the
sum of **whole** invariant blocks over \(P\) evaluated on \(t\) must
give the MW invariant value at \(\mathcal O\) on the given test class.
Neither a support equality between \(P\) and \(\mathcal O\) nor a
quotient map taking \(t\) to \(f\) is specified.

Each restriction also requires the weight-preserving identification of
old proper data and linear maps on lower tests. For every lower test
the sum over the corresponding MW classes must have the specified
ordinary expansion over the lower fibre of \(P\) on its image. This
uses children of strictly smaller derived dimension by `Term.smaller`.
The matching conditions for the two choices are separate, with empty
products of added factors at \(V\). Constructing a localization that
gives all these evaluations simultaneously and respects the transfers
is an additional input. Equality between the two transfers is not
assumed.

## The Levi terms

The change of places inside the ordinary calculation uses Arthur,
*A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), (2.8), §7, (8.1)–(8.7) and Proposition
10.3(b), pp. 137–141. In MW VI.2.3(8)–(9), p. 627, with the remark on
p. 629, write the enlarged distribution for each Levi as a sum of
products \(k_i^M\otimes A_i^M\). The contribution at \(V\) uses
\[
  \frac{|W_0^M|}{|W_0^G|}\sum_i r_M^G(k_i^M,K_{W\setminus V})
       \operatorname{Ind}_M^G A_i^M,
\]
summed also over the Levi classes above the given class. Thus a single
orbital block of \(G\) on a test extended to \(W\) does not in general
recover the distribution at \(V\). In `PermittedSetting`, `D.expansion`
uses (2.8) on each setting of the solution, including the smaller
auxiliary settings. Induction of the remaining distributions is expressed
by the adjoint restrictions. The auxiliary expansions enter the
rearrangement of the proper transfers in (10.12)–(10.13).

For arbitrarily large \(W\supseteq V\) containing the finite discrepancy
set \(E\), `rows` requires a common `EllipticTable` for each part.
`Fits` identifies the two realizations of the table as in
`OrdinaryHyperspecial`. Its full row uses the elliptic coefficient and
stable unit evaluation. For a proper Levi it records the restriction
coordinates, the separate enlarged elliptic coefficients, the stable
functions from the unramified system and the Weyl ratios. The common
elliptic inputs model the use of the same data outside \(W\). The
finite sets cover the contributing summands for both choices. For a
stable label \(\delta\), (10.11) includes the proper terms
\[
  \sum_{M\ne G}\frac{|W_0^M|}{|W_0^G|}
    \sum_\nu \operatorname{res}_M(\delta,\nu)
    \sum_\ell b^M_{\rm ell}(\nu\ell)\,s_M^G(\ell),
\]
with the restriction masked by the stable domain. The ordinary
comparison deduces the formula and the vanishing off the stable basis.

For example, for split \(SL_2/\mathbb Q\) take a good odd prime \(p\),
\(a=1+p\), and \(\gamma=\operatorname{diag}(a,a^{-1})\). Include the
other bad places of this class in \(V\), and add \(p\) to form \(W\).
The split regular class is nonelliptic in \(G\) and elliptic in the
diagonal torus \(T\). For the standard unit at \(p\), conjugation by
\(n(1/p)\) gives upper entry \((a-a^{-1})/p\), which is integral.
The upper and lower Iwasawa heights there differ, so a neighborhood
contributes positive weight to the torus integral. The invariant
expansion retains the \(T\) row with factor \(1/2\) and the two Weyl
positions. A zero full-group elliptic term therefore does not set the
orbital coefficient to zero. This example illustrates the formula.
The Lean implication takes its invariant expansions as inputs.

## Measures and transfer

For each added finite place choose a rational adjoint quotient of the
actual local group and a Borel Haar measure \(dg\). The chosen transporter
can be multiplied on the right by an element stabilizing the first
subgroup. This allows the good-position choice relative to the minimal
Levi, as in the apartment argument of MW VI.2.2, pp. 624–625.
The existence of a compatible correction with the data below is an input.
`WeightedTransport.ambient` uses these same group coordinates and
subgroups for the full and proper pairs \((G,M)\). Other pairs in the
unramified recursion have their own groups, levels and adjoint
transporters. For each pair \(r\), `WeightedTransport` requires a
bijection \(\tau_r\) of class indices from the second expansion to
the first, equality of the factors under that bijection, and functions
\(J_r,J'_r\) on class indices and arbitrary tuples of local functions.
Write \(u_v=1_{K_v}/\operatorname{vol}_{dg_v} K_v\) and similarly
\(u'_v\) for the second subgroup, the units of VI.1.1 in fixed Haar
coordinates. With \(a_v\) the chosen action, the required equations
for the two weighted values are
\[
 w_r(k)=J_r(k,u),\qquad w'_r(k')=J'_r(k',u'),\qquad
 J'_r(k',f)=J_r(\tau_r k',(f_v\circ a_v)_v).
\]
Adjoint Haar invariance gives \(u'_v\circ a_v=u_v\), yielding the
weighted identity in (8.1). Conversely, given that identity one could
take \(J_r,J'_r\) constant in the tuple. Thus the equations alone do
not characterize weighted orbital integrals. Their analytic realization
as in MW vol. 1, II.4.1–2, pp. 300–302, requires identifying the bounded
classes and normalized transfer factors, transporting weights,
discriminants and quotient measures, and treating any singular germs.
On test domains preserved by pullback one can extend the functions by
zero to the remaining tuples.

## Range and external hypotheses

`PermittedSetting` requires `Vram` contained in \(V\) at the chosen
setting. `R.LocalInputs.good` places `Vram ∪ Vfund` inside `V ∪ extra`
at every member of `Q`. In particular `Vfund` outside \(V\) lies in
`extra`. For each test `data` fixes matching auxiliary tests and gives
comparison rows at all sufficiently large enlargements satisfying the
place condition. Each added place must lie outside both exceptional sets
or belong to `extra`. The deduction can therefore use `Vfund \ extra`
as the exceptional set for the weighted lemma.

The Levi comparison uses `LocalModel` with its own type of places and a
nonempty finite subset. A surjection on datum classes identifies the
two aggregate values there with the transferred and endoscopic values.
The model supplies splitting and `SingleInputs` for each of its Levis
and places. These include germ reduction, ramified cancellation and
`fundamental`, the equality on rows satisfying the supplied `regular`
predicate when `ramified` is false.

In an arithmetic application one must identify the model subset with
the actual added places, and the predicates and rows with ramification
and the strongly regular generators. One must establish the local laws
throughout this range, including unit transfer and vanishing for new
data where used. At places excluded by Arthur's Assumption 5.2, p. 71,
this needs separate justification. The intended weighted identity is
the ordinary case of MW, vol. 1, II.4.1–4, pp. 300–304
(`moeglin-waldspurger-2016-twisted-stabilization-1`), with its
unramified hypotheses, good position and compatible normalizations.
It equates the weighted value of Levi transfer with the weighted
endoscopic sum. The deduction supplies neither those identifications
nor a new unconditional range for the local lemmas.

In each ordinary family the collection `Q` is closed under proper
auxiliary groups. `Products` and elliptic `GlobalOne` hold at the chosen
setting and its recursively occurring children, including the indicated
proper Levi inputs. `StableFactors` gives the second-factor condition
for stable products. The invariant expansions, transfer laws and these
inductive inputs are the ones of `OrdinaryHyperspecial`.

The eight explicit premises are `UntwistedLevelConjugacyStatement`,
`HyperspecialUnitStatement`, `AdjointInnerHaarStatement`,
`MWUnitTransferStatement`, `OrdinaryRestrictionStatement`,
`OrdinaryRecursionStatement`, `HyperspecialIndependenceStatement` and
`OrdinaryHyperspecialStatement`. The deduction uses no twisted global
stabilization theorem.
