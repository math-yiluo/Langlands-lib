# Separating finite-rank traces on simple modules

`Langlands.Stabilization.Spectral.FiniteRankSeparationStatement` is an algebraic
interpolation statement. Let $A$ be a unital complex algebra and $(M_i)_{i\in I}$
a finite family of pairwise inequivalent simple left $A$-modules. The complex
scalar action on each module agrees with restriction of scalars. Assume that for
each $i$ some $b_i\in A$ acts on $M_i$ by a nonzero operator of finite rank.
The modules themselves may have infinite dimension.

For a nonzero finite-rank complex linear map $B_i:M_i\to M_i$, put
$$
  \texttt{translatedTrace}(B_i,a)=\operatorname{tr}_{M_i}\big(\rho_i(a)\circ B_i\big).
$$
Here $\rho_i$ denotes the algebra action. `FiniteRankEnd.trace` uses the ordinary
trace on the image, with no dimension factor. The statement asks that for
**every** family of such $B_i$ and every $(c_i)\in\mathbb C^I$ there be a single
$a\in A$ for which all these traces equal the corresponding $c_i$. In particular,
taking the $c_i$ to be successive coordinate vectors separates the coefficients
of a linear relation in these functions of $a$.

## Origin and scope

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
X.5.3(iv)–(v), printed pp. 1207–1208, and X.5.4, multiplier lemma (ii),
printed pp. 1212–1213, use finiteness at fixed compact types and separation
by characters. The statement here is an internal strengthening of the
finite-family algebra needed for that argument. It extends the method of
`Langlands.FiniteSimpleTrace.exists_action_projection` by prescribing the action
only on the finite-dimensional images of the $B_i$. The nonzero finite-rank
action supplies a finite-dimensional invariant space for the commutant, which
allows the scalar form of Schur's lemma even on an infinite-dimensional module.

In the application one takes $B_i$ to be a test operator followed on its right
by the twist, $\rho_i(f)U_i$, as in the covariance convention of X.5.1,
printed p. 1204. Neither $U_i$ nor $B_i$ has to be an element of $A$. The
statement concerns only the algebraic step. Applying it to test functions
requires proving simplicity and inequivalence for the chosen action, finite
rank and nonvanishing, and realizing the left multiplication by admissible
tests. It includes no assertion about existence of multipliers or convergence
of infinite trace sums.
