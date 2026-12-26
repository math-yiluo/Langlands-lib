# The inverse of $\sigma-1$ on the root subspace

Let $\mathfrak q$ = `rootSubmodule H` be the sum of the nonzero weight spaces
of a split Cartan subalgebra $\mathfrak h$ of a finite-dimensional complex
Lie algebra $\mathfrak g$. Let $\sigma$ be an endomorphism of $\mathfrak g$
that preserves $\mathfrak q$ with $D_\star(\sigma)=\det(1-\sigma\mid
\mathfrak q)\neq0$ (`starDiscriminant`, `HarishChandraMap.lean`). This module
constructs $\Phi=(\sigma-1)^{-1}$ on $\mathfrak q$ and computes
$B(\Phi e,\Phi d)$ for root vectors $e$, $d$ of opposite weights. That value
is the factor $n_\chi(1-c_\chi)^{-1}(1-c_\chi^{-1})^{-1}$ of the function
$C^G_M$ of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, IX.1.7, printed p. 995 (identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`), where $c_\chi$ is their
$(\alpha)(\gamma)$ (IX.1.4). The proof of
`Langlands.Stabilization.Local.Archimedean.ArthurCasimirStatement` in
`ArthurCasimirProof.lean` uses these results. The declarations are internal
lemmas in the namespace
`Langlands.Stabilization.Local.Archimedean.ArthurCasimir`.

## Construction

- `lie_mem_rootSubmodule`: $[h,x]\in\mathfrak q$ for $h\in\mathfrak h$ and
  $x\in\mathfrak q$ (check on a spanning set of weight vectors,
  `rootSubmodule_eq_span`).
- `oneSubRestrict`, `starDiscriminant_eq`: $1-\sigma$ restricted to
  $\mathfrak q$; its determinant is $D_\star(\sigma)$.
- `oneSubEquiv`, `oneSubEquiv_apply`: when $D_\star(\sigma)\neq0$, $1-\sigma$
  is a linear automorphism of $\mathfrak q$
  (`LinearMap.equivOfDetNeZero`).
- `twistInverse`, `twistInverse_apply`: $\Phi=-(1-\sigma)^{-1}$ on
  $\mathfrak q$.
- `twistInverse_spec`: $\sigma(\Phi x)-\Phi x=x$.
- `map_twistInverse`: $T\Phi x=\Phi Tx$ for every linear $T$ that
  preserves $\mathfrak q$ and commutes with $\sigma$, since $T$ then
  commutes with $1-\sigma$ on $\mathfrak q$.
- `lie_twistInverse`: if $\sigma$ is a Lie algebra endomorphism,
  $h\in\mathfrak h$ is fixed by $\sigma$ and $[h,x]=cx$, then
  $[h,\Phi x]=c\,\Phi x$ (take $T=\operatorname{ad}h$).
- `pow_mem_rootSubmodule`: the powers $\sigma^k$ preserve $\mathfrak q$.
- `pow_twistInverse_sub`: telescoping,
  $\sigma^k\Phi x-\Phi x=\sum_{i<k}\sigma^ix$.
- `pow_twistInverse_eq_smul`: if $\sigma^kx=cx$ then
  $\sigma^k\Phi x=c\,\Phi x$ (`map_twistInverse` with $T=\sigma^k$).

## The orbit computation

Now let $\sigma$ be a Lie algebra automorphism with
$\sigma(\mathfrak h)\subseteq\mathfrak h$. Write $n_\chi$ =
`twistOrbitLength H σ χ` and $c_\chi$ = `twistRootValue H σ χ`.

- `twistOrbitLength_neg`: $n_{-\chi}=n_\chi$ when both weight spaces are
  nonzero. Since $\sigma^k(-\chi)=-\sigma^k\chi$
  (`iterate_twistWeight_neg`), the two minimal periods
  (`twistOrbitLength_spec`) coincide.
- `form_twistInverse`: let $B$ be an invariant form preserved by $\sigma$,
  $\chi\neq0$, $e\in\mathfrak g_\chi$ and $d\in\mathfrak g_{-\chi}$ (both in
  $\mathfrak q$) with $B(e,d)=1$. Then
  \[
   B(\Phi e,\Phi d)=n_\chi\,(1-c_\chi)^{-1}(1-c_\chi^{-1})^{-1}.
  \]
  *Proof.* Let $n=n_\chi$. Then $\sigma^ne=c_\chi e$ and
  $\sigma^nd=c_{-\chi}d$ (`twistRootValue_spec`, `twistOrbitLength_neg`).
  Since $\sigma^n$ preserves $B$ (`form_pow`),
  $c_\chi c_{-\chi}=B(\sigma^ne,\sigma^nd)=1$, so $c_{-\chi}=c_\chi^{-1}$.
  By `pow_twistInverse_eq_smul` and `pow_twistInverse_sub`,
  \[
   (c_\chi-1)\,\Phi e=\sum_{k<n}\sigma^ke,\qquad
   (c_{-\chi}-1)\,\Phi d=\sum_{l<n}\sigma^ld .
  \]
  Pairing them, `orbit_form_sum` gives
  $(c_\chi-1)(c_\chi^{-1}-1)\,B(\Phi e,\Phi d)=n\,B(e,d)=n$. As $n\neq0$,
  both factors $1-c_\chi$ and $1-c_\chi^{-1}$ are nonzero, and the formula
  follows.
