# The endoscopic trace at a pair of labels

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II,
X.5.9, p. 1218, gives two test formulations of (1). This statement
identifies the trace of the **endoscopic side** `B.atPair V ν c` in both
formulations. It leaves the comparison with the discrete spectrum of the
original group to a separate identity.

For a family `B` and a set of places containing `ram`, `B.Matches V`
chooses a test on each datum in `B.E V`. For such a choice `g`,
`B.pairTrace g ν c` is

\[
 \sum_{j\in E(V)} i(\widetilde G,G'_j)
 \sum_{\nu'\mapsto\nu,\ c'^{V}\mapsto c^{V}}
   \operatorname{tr}\bigl(\pi^{G'_j}_{\nu',\mathrm{st}}(c'^{V})(g_j)\bigr).
\]

The weights come from `B.weight` (VI.5.1). `sourceTrace` extends by zero
outside the finite set of data, and `weightedEndoscopic` restricts the
source pairs using the infinitesimal and Satake maps. The source trace
uses the corresponding part of the stable coefficients.

`B.MatchesTest V f g` requires `SphericalMatch` for each datum. There are
two ways to satisfy this condition.

* An ordinary match at `V` has the outside units on both sides and
  satisfies the transfer relation of `TransferTests.IsMatch`.
* A match at some larger level may have extra spherical factors. Both
  functions must be `SphericalTest`, with unit factors off a finite
  enlargement and bi-invariance under the outside compact at `V`.
  `HeckeSum` describes the action of a finite sum of spherical insertions
  on all constituents with an outside character. The base tests must
  match at `V`, and the inserted Hecke elements must have equal evaluations
  on Satake-related characters, as in X.5.6, p. 1215.

`AdelicPairTraceStatement` assumes `B.Inputs N`, in particular the
transfer comparison of X.5.7 on ordinary matches and bounds on the
transferred rows. It asserts existence of matches for tests with unit
factors off `V`. For every matching presentation it asserts finiteness
of the support of each restricted inner sum and equality of the displayed
expression with the trace of `B.atPair V ν c` at `f`. Thus the value is
independent of the choice of presentation. Existence of the extra
spherical presentations, `B.SphericalLifts`, packages the separate
factorization and spherical fundamental lemma inputs.
