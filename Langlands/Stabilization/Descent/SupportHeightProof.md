# Proof of height vanishing on rational support

`Langlands.Stabilization.Descent.supportHeight` proves
`SupportHeightStatement`. It expands the product formula argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.3 (1), p. 695, with the affine normalization from VI.1.1,
pp. 592–593. Write $\ell_v$ for `SupportHeight.localLog` at the place
$v$: the adelic character logarithm `characterLog` of the invariant
character $\chi$, evaluated on the adele `ofPlace` that has the given
component at $v$ and $1$ elsewhere.

## Local logarithms

- `SupportHeight.localLog_mul`: $\ell_v$ is additive on products, because
  insertion at $v$ is a group homomorphism and `characterLog_mul` holds.
- `SupportHeight.localLog_compact`: $\ell_v$ vanishes on a compact
  subgroup $K$ of $G(F_v)$. Insertion at $v$ is continuous
  (`continuous_ofPlace`), so it maps $K$ onto a compact subgroup of the
  adelic group, on which the logarithm vanishes by
  `characterLog_eq_zero_on_compactSubgroup`.
- `SupportHeight.localLog_twist`: $\ell_v(\theta(g))=\ell_v(g)$ when
  $\chi\circ\theta=\chi$. Evaluating at every place shows that inserting
  $\theta(g)$ at $v$ gives the image under $\theta$ of the adele obtained
  by inserting $g$. Functoriality of the adelic logarithm
  (`characterLog_map`) and the invariance `characterRestrict θ.hom χ = χ`
  then give the equality.
- `SupportHeight.localLog_meets`: if $g x_v\theta(g)^{-1}=k\xi_v$ with
  $k\in K_v$ and $K_v$ compact, then $\ell_v(x_v)=\ell_v(\xi_v)$. Apply
  $\ell_v$ to $g x_v=k\xi_v\theta(g)$, use the three lemmas above and
  cancel $\ell_v(g)$.

## Finite support

`SupportHeight.completed_finite` proves the first assertion. Outside the
finite set $V$, the function `SupportHeight.completed` takes the value
$\ell_v(\xi_v)$. This is zero whenever $\xi_v\in K_v$, which holds for
all but finitely many $v$, by `SupportHeight.localLog_compact`. The
values of the family $x$, used only on $V$, do not affect finiteness.

## The rational logarithm as a finite sum

`SupportHeight.eval_truncate` computes the logarithm of the truncation
`truncate` of an adele $g$ to a finite set $s$ of places (components of
$g$ on $s$, $1$ elsewhere) as $\sum_{v\in s}\ell_v(g_v)$, by induction on
$s$ with `truncate_insert`.

`SupportHeight.eval_completed` shows that if a finitely supported
function $f$ satisfies $f(v)=\ell_v(g_v)$ at every place, then
$\sum_v f(v)$ is the logarithm of $g$. The truncations of $g$ converge
to $g$ along increasing finite sets (`tendsto_truncate`), and the
logarithm is continuous (`continuous_characterLog_eval`), so the
logarithms of the truncations converge to that of $g$. Once $s$ contains
the support of $f$, these logarithms equal the constant $\sum_v f(v)$.
Uniqueness of limits gives the equality.

## The main theorem

Let $\gamma$ be a rational point and $x_v=\gamma_v$. On $V$ the function
`SupportHeight.completed` is $\ell_v(\gamma_v)$ by definition. Outside
$V$ it is $\ell_v(\xi_v)$, which equals $\ell_v(\gamma_v)$ by
`SupportHeight.localLog_meets` and the hypothesis `SupportHeight.Meets`
at $v$. Thus `SupportHeight.eval_completed` applies to the diagonal adele
of $\gamma$ and identifies `SupportHeight.height` with its logarithm.
This adele lies in the norm-one subgroup (`rationalNormOne`, from the
product formula `characterNorm_rational`), so its logarithm is zero by
`characterLog_eq_zero_iff`.
