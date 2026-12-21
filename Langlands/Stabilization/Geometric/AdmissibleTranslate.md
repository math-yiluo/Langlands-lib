# Separating central translates on admissible tests

Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §2 pp. 15–18 and §9 pp. 129–131,
uses the sums over central translates in (9.3) and (9.4) to compare
individual unipotent coefficients. `AdmissibleTranslateStatement` gives
a sufficient condition for this step. It is a consequence of the
localization assertion in `CentralTranslateStatement` that allows the
order of a distribution to be bounded separately on each compact set.
This distinction matters for derivatives of distributions as in Arthur,
*A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), §1 pp. 16–18.

## Statement

Let \(E\) be a complex vector space, \(X\subseteq E\) a set of tests,
and \(\rho\) a unital action of a complex algebra \(A\) preserving \(X\).
For each \(z\in Z\) let \(D_z\) be a complex linear form on \(E\).
It can represent a whole linear combination at one translate.
Assume the following for each \(f\in X\).

* Only finitely many \(z\) have \(D_z(\rho(U)f)\ne 0\) for some \(U\in A\).
* For each \(z\ne y\) there are a central \(T\in A\), distinct complex
  numbers \(a,b\) and nonnegative integers \(m,n\) such that for all \(U\in A\)
  \[
  D_z(\rho((T-a\cdot 1)^mU)f)=0,\qquad D_y(\rho((T-b\cdot 1)^nU)f)=0.
  \]
* The finite sum \(\sum_z D_z(f)\) is zero.

Then each \(D_z\) vanishes on \(X\). If on \(X\) it is given by a
finitely supported linear combination of an independent family of functions
\(B_j:X\to\mathbb C\), every coefficient of that combination vanishes.
The family and its index type may be chosen separately for each \(z\).

## How to apply the criterion

Fix \(f\) and pull the forms back to \(A\) by \(U\mapsto \rho(U)f\).
Left multiplication on \(A\) gives the operator algebra for
`CentralTranslateStatement`. The hypotheses now hold on this whole
vector space with the exponents for \(f\). Isolating the chosen
translate at \(1\in A\) proves vanishing at \(f\).
Independence is used only after varying \(f\) over \(X\).
In particular \(X\) need not be closed under addition.

For (9.3) the intended set consists of admissible tests at \(V=S\).
For (9.4) one further imposes vanishing of stable orbital integrals and
uses the remaining family on the complement of the stable basis indices.
The criterion requires preservation of the relevant set, control of the
translates on each multiplier orbit, the displayed power identities and
independence on the restricted tests. It leaves these analytic and
geometric hypotheses to be verified in each application.
