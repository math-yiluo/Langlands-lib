# Proof of the stable regrouping and error estimate

`stableExpansion` proves `StableExpansionStatement` with all eight universe
parameters of the statement. It follows the proof of the proposition in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.7, printed pp. 289–292: the defining subtraction (1), the ordinary
expansion (2), the regrouping (3) and the contributions (4), (5) and (6) of
the Levi spaces $\tilde L\ne\tilde G$, $\tilde G$ and $\tilde M$. The other
results used there enter as hypotheses of the statement: the expansions of
the smaller stable terms, transfer commuting with induction, Theorem 1.16
and the stability of $\sigma^{\tilde L}_J$ for $\tilde L\ne\tilde G$. The
proof is a finite computation with these inputs together with the control
of the error terms.

## Normalization

* Measures. As in `StableExpansionStatement`, every term is expressed in the
  Haar coordinates fixed in `Sigma`. The proof is linear algebra in these
  coordinates and introduces no change of measure.
* Germs. Germs are taken at $1$ of functions on `Torus F I`, the coordinates
  of $A_{\tilde M}(F)$. MW's equivalence of germs is `Equivalent S d`: for
  some $r>0$ and every $c>0$ the difference is bounded by $C\,d(a)^r$ near
  $1$ on the set `domain S d c` of `LogGerm`, determined by the roots $S$
  and the radius $d$.
* Endoscopic weights. In (1) the coefficient
  $i_{\tilde M}(\tilde G,\tilde G'(s))$ is `endoscopicFactor` with Levi index
  one and the ambient `matrixCenterIndex`, as in `stableWeighted`. It
  vanishes for nonelliptic data. In (3), `LeviProjection.fiber` weights an
  ambient parameter $t$ over $s$ by $i_{\tilde L'(s)}(\tilde G,\tilde G'(t))$,
  the index at the Levi divided by the ambient index. `LeviProjection.lower`
  multiplies by $i_{\tilde M}(\tilde L,\tilde L'(s))$. The identity
  parameter `none` of each row is elliptic with index one, so its weight
  is one.
* Classes and signs. The classes $J\in\mathcal J^{\tilde L}_{\tilde M}(B_{\mathcal O})$
  are `(R l).indices none`; those of a smaller datum are
  `(R l).indices (some i)`. All use one denominator $N$. Every term of a row
  is evaluated by the same functional $w_l$ or $v_l$, so a sign common to
  the row passes unchanged through the computation.

## One row and one class

Fix a row $l$ and a class $J$. Let $c_i$ be the weight `factor` of a
nonidentity parameter $i$ of the row and $\pi_{iJ}$ its `projected`
coefficient. `sigma_at` proves
$$
 w_l(\rho^l_J(\delta))-\sum_i c_i\,w_l(\pi_{iJ}(\delta))=w_l(\sigma^l_J(\delta)).
$$
The sum in `sigmaJ` runs over the parameters satisfying `contributes`. The
other parameters add zero, since `projected` vanishes for them. On the
contributing ones, `projected` is the tensor map of `sigmaJ` applied to the
smaller coefficient, and linearity of `evaluate` gives the identity.

`sum_sigma` sums this over the classes of the row and interchanges the
finite sums. For an elliptic parameter, `contributes` requires $J$ to lie in
the parameter's class set, so the projected coefficient vanishes outside
it. That set is contained in the ordinary one by hypothesis, so the sum may
be taken over the smaller set. A nonelliptic parameter has weight zero.
This is the definition 3.5(1) in the form used on pp. 291–292.

## Regrouping

Put $Y_{il}=\sum_J X_{ilJ}$, summed over the classes of $\pi_l(i)$. The
intermediate elliptic indices are nonzero, so `LeviProjection.sum_column`
rewrites $\sum_i \operatorname{column}(Y)_i$ as
$\sum_l \operatorname{lower}_l(\operatorname{fiber}(Y)_l)$. This regrouping by
Levi space and image parameter, with the factorization of indices of II.2.5,
gives (3). All parameters in the fibre over $u$ share the class set of $u$.
So `fiber_indices` moves the sum over classes outside the sum over the fibre.

`subtract_row` splits `lower` by `Fintype.sum_option` into the identity,
with weight one, and the nonidentity parameters. For an elliptic one it
substitutes, class by class, the hypothesis identifying the fibre with
$w_l$ of the projected smaller coefficient. A nonelliptic one has weight
zero. Combined with `sum_sigma` this gives
$$
 \sum_J w_l(\rho^l_J(\delta))-\operatorname{lower}_l(\operatorname{fiber}(Y)_l)
 =\sum_J\bigl(w_l(\sigma^l_J(\delta))-\operatorname{fiber}(X_{\cdot\cdot J})_l(\mathrm{none})\bigr).
$$
For $l\ne G$ the hypotheses give a stable lift $\tau_{lJ}$ of
$\sigma^l_J(\delta)$ and its evaluation rule, so the summand is
$v_l(\tau_{lJ})$. This is the difference of (2) and (4), and at $l=M$ of (2)
and (6). At $G$ no ambient parameter projects to `none`. The identity fibre
is empty and the summand is $w_G(\sigma^G_J(\delta))$, the difference of
(2) and (5).

## Representatives and errors

`stableWeighted` is the ordinary map minus `endoscopicWeighted` with source
index one, which is (1). `transfer_expansion` writes the endoscopic part at
$\gamma(a)$ as $\sum_i c_i\,Q_i(\gamma(a))(f_i)$. For an elliptic ambient
parameter it multiplies the representative and estimate of the smaller
expansion by $c_i$ using `Equivalent.smul`. For the other parameters $c_i=0$
and the representative is $0$. `sum_representatives` adds these by finite
induction with `Equivalent.add`, so the resulting representative $k$ has
germ $\sum_i\operatorname{column}(Y)_i$.

`stableExpansion` subtracts $k$ from the representative $g$ of the ordinary
expansion, using `Equivalent.smul` with $-1$ and `Equivalent.add`. Linearity
of `germ` and the regrouping give
$\sum_l\bigl(\sum_J w_l(\rho^l_J(\delta))-\operatorname{lower}_l(\operatorname{fiber}(Y)_l)\bigr)$.
Splitting off $G$ with `Finset.add_sum_erase` and applying the preceding
section to each row proves the first conclusion.

## The stable top term

For the second conclusion assume stable lifts at $G$ and that $v_G$ is the
restriction of $w_G$ along `stableInclusion`. `evaluate_stable` shows that
evaluating a tensor of `stableCoefficient` by $w_G$ equals evaluating the
stable tensor by $v_G$. It checks this on simple tensors and extends by
additivity. So $w_G(\sigma^G_J(\delta))=v_G(\tau_{GJ})$ for every class, and
the same representative has germ $\sum_l\sum_J v_l(\tau_{lJ})$. This is
MW's deduction of (ii) from (i) once $\sigma^{\tilde G}_J$ is stable.
