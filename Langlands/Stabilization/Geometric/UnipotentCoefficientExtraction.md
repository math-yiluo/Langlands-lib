# Passage from the translated sums to unipotent coefficients

`UnipotentCoefficientExtractionStatement` formulates the coefficient
step in Arthur, *A stable trace formula III. Proof of the main theorems*,
§9, pp. 129–131. It specializes §2, (2.1)–(2.3) to $V=S$. The elliptic
coefficients are the coordinate families of `CoefficientFamilies`,
corresponding to *A stable trace formula I. General expansions*, §7,
(7.3)–(7.4). This statement takes the vanishing of the two sums as
separate premises in the respective implications. It uses neither the
current group's comparison of general coefficients nor any spectral
classification.

## Data and conclusions

Let $G$ be a global $K$-group, `Q` its centre, $(Z,\zeta)$ its central
data, `T` its specified space of geometric tests at $S$, `D` the
distribution basis and `C` the coefficient families. Take a finite place
$q\in S$. Assume compact support modulo the torus, closure under stable
clopen cutoffs at $q$, invariance of the test space under the rational
central translations bounded outside $S$, and `Q.TrivialOnTorusKernel`.
The last condition ensures that $\tau_z f=f_z$ depends only on the
class $z$ in `Q.BoundedQuotient Z S`.

Use `emptyIndexed D` and `emptyUnit D` for the empty unramified product.
On `D.ΓellUnip` the coefficient `aUnipS` equals `aEll`, and on
`C.ΓEunip` the coefficient `aEndUnipS` equals `aEndEll`. For each test
only finitely many central classes give a nonzero difference
\[
 E_z(f)=I^{\mathcal E}_{z,\mathrm{unip}}(f;S)-I_{z,\mathrm{unip}}(f;S).
\]
The invariant evaluations $f\mapsto f_G(z\alpha)$ for all pairs
$(z,\alpha)$ with $\alpha\in$ `C.ΓEunip` are linearly independent on
`T.adm`. Under `C.EllipticInputs`, (9.3) on this subspace implies
\[
 a^{G,\mathcal E}_{\mathrm{ell}}(\alpha)=a^G_{\mathrm{ell}}(\alpha)
 \qquad(\alpha\in\Gamma^{\mathcal E}_{\mathrm{unip}}).
\]

If $G$ is quasi-split, `bUnipS` equals `bEll` on `C.ΔEunip`, and for
any test only finitely many $S^G_{z,\mathrm{unip}}(f;S)$ are nonzero.
Assume the stable span condition on the extended basis and the kernel
description by forms supported over single local geometric classes
modulo the torus at $q$. If translations preserve `D.stablyNull`, the
evaluations $f\mapsto f_G^{\mathcal E}(z\beta)$ are linearly independent
on `T.adm ⊓ D.stablyNull` for all pairs with
$\beta\in\Delta^{\mathcal E}_{\mathrm{unip}}\setminus\Delta_{\mathrm{unip}}$.
The implication from (9.4) on this subspace to
\[
 b^G_{\mathrm{ell}}(\beta)=0
 \qquad(\beta\in\Delta^{\mathcal E}_{\mathrm{unip}}
                    \setminus\Delta_{\mathrm{unip}})
\]
uses only the stable span and kernel conditions beyond the common
hypotheses, since it suffices to isolate the identity translate.

## Why extraction applies to these sums

The unique bounded class in the empty product belongs to the corresponding
unipotent summation set whenever an index under consideration witnesses
membership. Both product maps preserve that index and the orbital factors
are one. Hence the three coefficient identities need no assumption that
an unipotent summation set is nonempty independently of its index.

The identity semisimple classes form a single stable part. The two
elliptic coordinate vectors and the residual coordinates there have finite
support. `UnipotentLocalizationStatement` bounds the relevant central
classes uniformly under shrinking support and supplies a cutoff to retain
one class. Applying the sum identity to a cut test at the identity leaves
a finite relation on the unipotent part. On the invariant side the
ordinary elliptic basis indices occur in the extended range by inversion
of the two change-of-basis matrices. `EllipticInputs` gives zero ordinary
coefficient off the ordinary elliptic subset. On the unstable side the
stable indices vanish on the original test. Independence on the restricted
spaces is the content of `AdmissibleUnipotentIndependenceStatement`.
For a finite relation among all translated evaluations one isolates each
translate in turn and uses the inverse translation. Central translation
preserves the adjoint polynomial and thus admissibility.

The finite place belongs to the original set. No enlargement of $S$,
reduction back to a smaller set, or descent to nonunipotent semisimple
parts is asserted here. The analytic test space conditions remain explicit.
