# Transfer of a stable semi-finite trace

`TransferTests.transfer` is the ordered trace formula of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.5.7 (1), p. 1215. Here $G$ is the original group and $J$
is the group on which the stable semi-finite combination $a$ is given.
At a test $f$ on the original side, choose a finite set $V$ and a
matching test $g$ on the stable side, both having the prescribed units
outside $V$. Evaluate

$$
  \sum_{\nu'}\left(\sum_{c'{}^V}
       \operatorname{tr}\pi'_{\nu',\mathrm{st}}(c'{}^V)(g)\right).
$$

`TransferTests.IsMatch` uses the finite products of the local rows of
`Endoscopy.Global.MatchingFamily`, extended by the reference units and
allowing stable orbital equivalence on the target. `transferStage` groups
the infinite places into one block. The lower bound `bad` contains the
ramified places of the stable spectrum. In the intended application it
also includes all exceptional places of the endoscopic datum and levels.

`TransferTests` assumes the following comparison data.

* The orbital families, matching rows and `MatchingFamily.Inputs` supply
  local existence, stable determination and matching of the two units
  outside `bad`. The unit case of X.5.6 suffices for level independence.
* `ordinary` and `stable` put the two spaces of adelic representation
  tests in their respective restricted tensor spaces. At each admissible
  level the input with outside units has a finite tensor representative.
  The stable class of each finite orbital match for it lifts to an adelic
  representation test with outside units at that same level.
* When two target tests have equivalent stable orbital images, the
  difference of their vectors of irreducible character values belongs to
  the finite linear span of the vectors of stably null products at allowed
  levels. This is an explicit comparison of the orbital quotient with
  the test criterion in X.5.5, independent of the coefficients $a$.

`AdelicTransferTraceStatement` asserts existence of a match at every
admissible level with the given units, hence eventually for every test.
The fallback value zero in the definition is therefore unused. For a
stable semi-finite combination the inner sum has finite support at each
$\nu'$ and the series of the inner sums converges absolutely to the same
value at every such choice. That value also equals the trace on any
adelic match. The statement is conditional on the indicated comparison
and matching inputs. Realization of the transferred trace by a semi-finite
representation on $G$ is a separate assertion of X.5.7.
