# Proof of the correction family laws

`Langlands.Stabilization.Local.Weighted.correctionFamilyLaws` proves
`CorrectionFamilyLaws`, the finite-root calculation behind the comparison
$r_{\tilde P}=c_{\tilde P}\,r^{\rm Art}_{\tilde P}$ in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. The definitions are those of
`Langlands.Stabilization.Local.Weighted.Correction`. Each chamber product
there is a finite product of factors
$\exp\bigl(\Lambda'(\rho(\alpha))\cdot i\log b_\alpha\bigr)$ with
$\Lambda'=\tfrac12\Lambda$, indexed by the restricted roots of the chamber.
The proof first establishes general lemmas about `correctionFamily` for an
arbitrary coefficient map `ρ : a → a`. The four assertions are then
specializations.

## Algebraic laws

`rootCorrection_add` and `correctionFamily_add` show that a factor and a
chamber product turn a sum of coefficient maps into a product. The exponent
is real-linear in $\rho(\alpha)$, and `Complex.exp_add` and
`Finset.prod_mul_distrib` do the rest.

`arthurCorrectionFamily_eq` is the regrouping of Arthur's double product.
For a restricted root $\alpha$, `restrictedRoot_smul`, the linearity of
orthogonal projection, writes the projected sum $\rho_0(\alpha)$ as
$\sum_\beta \rho^{\rm Art}(\beta)\,\check\beta_{\tilde M}$ over the
indivisible $\beta$ restricting to $\alpha$. Linearity of $\Lambda'$, the
real cast of a finite sum, distributivity over the factor $i\log b_\alpha$
and `Complex.exp_sum` turn the single factor for $\rho_0$ into the inner
product over $\beta$.

The comparison family is by definition the chamber product for
$\rho-\rho_0$. After the regrouping, `correctionFamily_add` and
$(\rho-\rho_0)+\rho_0=\rho$ give $r=c\,r^{\rm Art}$ pointwise, that is,
`r = familyMul a c r₀`.

`correctionFamily_zero` shows that every chamber product is $1$ at
$\Lambda=0$, since each exponent vanishes. This gives the third assertion
for $r$ and $c$ directly and for $r^{\rm Art}$ after the regrouping.

## Family conditions

`contDiff_correctionFamily` proves smoothness of any chamber product in
$\Lambda$. Evaluation at a fixed vector is a continuous linear function of
$\Lambda$. Composition with the real-to-complex embedding, multiplication
by a constant and the complex exponential stays smooth, and so does a finite
product (`contDiff_prod`).

For the wall condition, `restrictedRoot_ne_zero_of_mem_parabolics` shows
that no root of a chamber `S ∈ parabolics R a` restricts to zero. The chamber
is the set of roots positive at a regular point $h\in\mathfrak a$, and
$\langle\beta,h\rangle$ equals the inner product of the restriction of
$\beta$ with $h$. `correctionFamily_eq_of_isAdjacentAlong` assumes that the
coefficient of every nonzero restricted root of `R` is a real multiple of
that root. Let `S` and `S'` be chambers adjacent along `v` and let
$\Lambda(v)=0$. If a restricted root $\alpha$ of either chamber equals
$t v$, then $\rho(\alpha)=s\alpha=st\,v$ is annihilated by $\Lambda$. Its
factor is therefore $1$. By `Finset.prod_filter_of_ne` each chamber product
equals the product over its restricted roots that are no multiple of `v`.
The third clause of `IsAdjacentAlong` says that a root whose restriction is
no multiple of `v` lies in `S` exactly when it lies in `S'`. Hence these two
filtered sets of restricted roots agree, and so do the products.
`isFamily_correctionFamily` combines smoothness and the wall condition into
`IsFamily R a (correctionFamily a ρ b)`.

In the last assertion the hypotheses give this root-line condition for
$\rho$ and for $\rho_0$. For $r$ the lemma applies directly. For
$r^{\rm Art}$ it applies after the regrouping. For $c$ it applies to
$\rho-\rho_0$, since $t\alpha-t_0\alpha=(t-t_0)\alpha$. The proof uses only
the clause of `IsAdjacentAlong` about roots off the line of `v` and none of
its statements about simple roots.
