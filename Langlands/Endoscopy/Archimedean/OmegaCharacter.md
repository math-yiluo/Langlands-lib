# Distribution characters of Hilbert space ω-representations

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
IV.1.2, p. 427, define the character on smooth compactly supported tests
by the trace of the integrated twisted operator. `OmegaCharacterStatement`
is a Hilbert space version with a fixed Haar measure $dg$ on a real reductive
group $G$. It uses the hypothesis `HasKTypeMultiplicityBound` from the
ordinary global character theorem. Each irreducible continuous type of the
maximal compact subgroup has finite multiplicity at most $C$ times its
dimension in the ordinary action $\pi$. This explicit hypothesis replaces
the source's admissibility and finite length assumptions here.

For an ω-representation $(\pi,\widetilde\pi)$ of a twisted space $X$,
there is a unique complex linear functional $D$ with the following properties.

* In every chart $g\mapsto g\delta$ it satisfies the trace relation
  `HasTrace`, with
  $D(f)=\operatorname{tr}\big(\int_G f(g\delta)\pi(g)\widetilde\pi(\delta)\,dg\big)$.
  In particular the trace is independent of $\delta$.
* `IsTestDistribution` requires that in each such chart $D$ is induced
  by a distribution on $G$. On each fixed compact set in local coordinates
  this means a bound by a finite sum of uniform derivative norms, as in
  `ManifoldTestFunction.IsDistribution`.
* For $x\in G$ the function $f_x(\gamma)=f(x^{-1}\gamma x)$ is again
  a test and $D(f_x)=\omega(x^{-1})D(f)$. The inverse in this formula
  comes from the right action law for $\widetilde\pi$.

The assertion concerns tests on $X$. Descent to the space of twisted
orbital integrals in IV.1.2 is a separate assertion.
