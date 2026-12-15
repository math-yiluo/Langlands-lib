# Regular cutoffs and limits of traces for cyclic induction

Let $F$ be a nonarchimedean local field of characteristic zero.
`cyclicInductionRegularExhaustion` constructs an increasing sequence
of clopen conjugation-invariant subsets of $\mathrm{GL}_n(F)$ whose
union is the regular semisimple locus. The construction extends the
characteristic coefficient cutoff in `CyclicInductionRegularCutoffMatching`
from one neighbourhood to a sequence. Cover the open set of separable
monic polynomials in coefficient space by clopen subsets. Second
countability gives a countable subcover. Pull the finite partial unions
back by the characteristic coefficient map.

`tendsto_integral_clopen_exhaustion` applies dominated convergence to
a locally integrable function multiplied by a locally constant, compactly
supported test. The norm of the uncut integrand is an integrable majorant.
The cutoffs eventually equal the full test at each point of the union,
which is assumed conull.

For $G=\mathrm{GL}_{md}(F)$ and $H=\mathrm{GL}_m(E)$, with restriction
of scalars from a finite extension $E/F$, the following two consequences
apply to the same exhaustion of the regular set in $G$.

* Suppose $\pi$ is an irreducible $\kappa$-lift of $\tau$ with
  intertwiner $A$ and constant $c$. Let $g_j$ be any regularly supported
  transfers on $H$ of the cutoffs of a test $\varphi$ on $G$. Then
  `tendsto_kappaLift_cutoff_traces` proves that $c\,\mathrm{tr}\,\tau(g_j)$
  tends to the twisted trace of $\varphi$ on $\pi$. The lift identity
  applies at each index. The limit uses `regularSemisimpleOpenConull`
  and the locally integrable twisted character obtained from
  `kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage`.
* Given one regular semisimple restriction, `ae_mem_restriction_exhaustion`
  uses `cyclicInductionRestrictionConull` to obtain full measure for the
  union of the pulled-back sets in $H$. For any test $f$ on $H$ and
  irreducible admissible $\tau$, `tendsto_restriction_cutoff_traces`
  gives convergence of the traces of these cutoffs to the trace of $f$,
  by `characterLocalIntegrability`.

The two limits give a way to compare traces without assuming that
$\varphi$ itself has regular support. They impose no relation between
$\varphi$ and $f$.
