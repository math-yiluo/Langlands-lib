# Proof of the corrected twisted product formula

`Global.Twisted.productFormula` proves
[`ProductStatement`](GlobalTwistedStatement.md) with its three explicit
compatibilities of duality with localization. The toral data and the
normalizations of the local terms are described in
[GlobalTwisted](GlobalTwisted.md). Write
$B(a)=\langle\operatorname{obs}(\delta_a),\kappa_a\rangle$ for
`a.obs.value`. The proof gives the relative product $B(a)/B(b)$ for
$\Delta_D$ and $B(b)/B(a)$ for $\Delta'$. Each `HasFiniteProduct` conclusion
includes finiteness of the set of places where the factor differs from one.

The argument follows Kottwitz and Shelstad, *Foundations of twisted
endoscopy*, §7.3, pp. 109–113
(`kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256
`1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`).
The two signs are those of their *On splitting invariants and sign
conventions in endoscopic transfer*, (5.3.1) and (5.4.1), pp. 13–14,
with the correction to Lemma 7.3.A and Corollary 7.3.B on p. 15
(`kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256
`eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`).

## The one-point terms

`local_pairings` applies compatibility to the adelic lift and the dual
cycle. Substitution of the projected cycle gives the global pairing and
finite support of the local evaluations. For the improved splitting term
the projected cycle is one. Bilinearity forces its pairing to be one,
since a unit equal to its square is one.

For each orbit `root_product` applies the decomposition of the character
to the diagonal idèle of the nonzero restricted-root argument of Lemma
4.3.A. `ideleClassMap_diagonalUnits` sends this idèle to the identity
of the class group, so the character value is one. Induction on a finite
set of orbits combines these identities, retaining finite support.

`det_product` identifies the finite places with Mathlib's finite places
using `NumberField.FinitePlace.equivHeightOneSpectrum`. All the infinite
places and the finite places in the support of the determinant's
absolute value form a finite disjoint sum. Splitting this finite product
and applying `NumberField.prod_abs_eq_one` gives one, with multiplicity
at infinity. The support of the discriminant is contained in the same
support. On this finite set `disc_product` takes square roots using
`Real.sqrt_prod` and nonnegativity at each place, then views the equation
in $\mathbb C^\times$.

## The pairing of two matches

For the relative lift, `local_pairings` identifies the product of the
local $\Delta_{III}$ terms with the pairing of $V_1$ with $A_1$ in
(7.3.4)–(7.3.5). To compute this pairing, `comparison_value` uses the
two maps $i,j$ into the middle complex and the quotient map $q$ out of it.
Write $z,z_0$ for the two obstruction cycles and put
$k=q^*A_1$. The given comparison of geometric representatives identifies
$V_1$ with $q_*(i_*z/j_*z_0)$ up to a boundary. Descent of the pairing
removes this boundary, and naturality for (7.3.6) moves $q$ to the dual
side. The identity

$$ (i_*z/j_*z_0)\,j_*z_0=i_*z $$

allows `mul_left` to compute the pairing of the quotient using cycles only.
`pull_pairing` applies naturality to each inclusion in (7.3.7). The two
comparisons of dual representatives then allow `change_right` to replace
$i^*k,j^*k$ by $\kappa,\kappa_0$. This proves (7.3.3), with the quotient
in the order $B(a)/B(b)$ of the statement.

## Signs and absolute factors

`prime_at` and `renormalized_at` reduce to the local formulas by cases
on the place. Their product cancels all terms except the square of the
discriminant ratio. For `ratio_product` the finite products of the three
one-point ratios are one. Inverting the root ratio therefore leaves the
obstruction quotient for $D$, while inverting the joint splitting and
third term gives the reciprocal quotient for the prime convention.
Thus, with $B_D=B$ and $B'=B^{-1}$, multiplying by the signed value at
$b$ gives the global-reference formula of Corollary 7.3.B,

$$\Delta_{\mathbb A,n}(a;b)=\left(\prod_v R_{n,v}(a,b)\right)B_n(b)
  =\frac{B_n(a)}{B_n(b)}B_n(b)=B_n(a).$$

Fix either convention $n$ and a family of local absolute factors $\Delta_v$
with the prescribed ratios. Cancellation gives
$R_{n,v}(x,b)=R_{n,v}(x,a)R_{n,v}(a,b)$. If the first factor on the right
has finite multiplicative support, so does the left side. Multiplying
this identity over all places and then by $B_n(b)$ proves
$\Delta_{\mathbb A,n}(x;b)=\Delta_{\mathbb A,n}(x;a)$.

For any prescribed place $v_0$, `normalize` sets

$$\Phi_v(x)=\frac{\Delta_v(x)}{\Delta_v(b)}
\begin{cases}B_n(b)&v=v_0,\\1&v\ne v_0.\end{cases}$$

The scalar cancels from every local ratio, and the product at $b$ is
$B_n(b)$. This allows any $v_0$ in place of the example at infinity
over $\mathbb Q$ on pp. 112–113.

Finally `absolute_product` applies to any family with finite product
$B_n(b)$ at $b$. If $R_{n,v}(x,b)$ has finite multiplicative support,
both factors on the right in $\Delta_v(x)=R_{n,v}(x,b)\Delta_v(b)$ have
finite multiplicative support. Their product over the places gives
$\Delta_{\mathbb A,n}(x;b)$. At $x=a$ this support condition follows
from `ratio_product`, so the product of the local absolute factors at
$a$ equals $B_n(a)$.
