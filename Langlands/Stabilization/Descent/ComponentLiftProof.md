# Proof of surjectivity on the connected centres

`componentLift` proves `ComponentLiftStatement`, the lifting step at
(27) and after (29) of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VI.6.10, pp. 742 and 744. The proof kills the
global and the local component obstructions by successive factorial
powers. The module imports only the statement module
`Langlands.Stabilization.Descent.ComponentLift`.

As on the statement's page, write $a$ and $b$ for `first` and `second`.
Let $n$ be the factorial of the index of the image of `cover` in
$\ker a$, and let $m$ be the product over the places $v$ of the factorials
of $[L_v:L_v^0]$. In Lean these indices are the relative indices
`c.cover.range.relIndex c.first.ker` and `(c.L₀ v).relIndex (c.L v)`,
which are nonzero by hypothesis. The factorials are positive, so
$nm\neq0$.

Given a target $y$, the hypothesis `RootableBy (c.H₀ v) ℕ` gives
coordinatewise $nm$-th roots $w_v$ in $H_v^0$ with $w_v^{nm}=y_v$. By
surjectivity of $(a,b)$, lift the pair consisting of the identity of $U$
and the classes of the $w_v$ modulo $L_v$ to an element $x$ of $X$.

Since $x$ lies in $\ker a$, $x^n=\mathrm{cover}(z)$ for some $z$ in $Z$.
Indeed, every positive integer at most the index divides its factorial,
so `Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd` applies. The relation
`commute` between $b\circ\mathrm{cover}$ and the reduction of `loc`
gives equality of the classes of $w_v^n$ and $\mathrm{loc}(z)_v$ modulo
$L_v$. Hence the quotient $t_v=w_v^n/\mathrm{loc}(z)_v$ lies in $L_v$.
The same relative index lemma puts $t_v^m$ in $L_v^0$, since the local
factorial divides $m$.

The image of $(z^m,(t_v^m)_v)$ under `ComponentDiagram.assemble` has
coordinate $\mathrm{loc}(z)_v^m t_v^m=w_v^{nm}=y_v$ at each $v$, proving
the assertion.
