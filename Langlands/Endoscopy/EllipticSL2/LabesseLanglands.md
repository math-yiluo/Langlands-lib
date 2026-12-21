# Reference element and basis in the elliptic SL₂ factor

`Langlands.Endoscopy.EllipticSL2.llFactor` specializes the nonsplit
$d(\gamma)$ of J.-P. Labesse and R. P. Langlands, *L-indistinguishability
for SL(2)*, §2, pp. 729–731, to determinant one
(`labesse-langlands-1979-l-indistinguishability-sl2`, PDF pp. 4–6, SHA-256
`fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`).
The comparison uses the final formula of T. Kaletha, *Lectures on the
Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75
(`singapore-endoscopy-beyond-2024`, PDF pp. 87–88, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Work in $E=F(\eta)$ with $\eta^2=d$ nonsquare over a field of characteristic
zero. Use the [same absolute value and scalar](Factors.md) $v$ and $L$
in both formulas. For $z=a+b\eta$ of norm one and $r=a_0+b_0\eta\in E^\times$
use the eigenvalue orders $(z,\bar z)$ and $(r,\bar r)$. Take $bb_0\ne0$.
In the notation of Labesse and Langlands $r$ plays the role of $\gamma^0$
in the ambient torus. Its norm is unrestricted. `eigenvalue_ratio` and
`eigenvalue_difference_sq` use $x-\bar x=2\eta\operatorname{im}(x)$ to
identify the ground-field quantities
$$
 \frac{z-\bar z}{r-\bar r}=\frac b{b_0},\qquad
 (z-\bar z)^2=4db^2.
$$
The determinant denominator is one. Thus `llFactor` is
$L\,\kappa(b/b_0)\sqrt{v(4db^2)}$. The Lean formula extends to zero
coefficients by zero. Under [LocalClasses](Local.md), `llFactor_eq_base`
rewrites it as $\kappa(b_0)B(z)$ by multiplicativity and the discriminant
identity.

The basis $(1,\eta)$ on p. 731 gives `llEmbed` with rows $(a,db)$ and
$(b,a)$. The permutation $P$ interchanging basis vectors has determinant
$-1$ and conjugates $M_d(z)$ to this matrix. `classSign_ll` uses cyclic
invariance of trace and observes that for
$\delta=g^{-1}\operatorname{llEmbed}(z)g$ the transporter from $M_d(z)$
is $g^{-1}P$. Thus its sign is $\kappa(-1)\kappa(\det g)$ under
`LocalClasses`. Multiplication by this sign and cancellation of
$\kappa(-1)^2$ gives `llFactor_weighted`,
$$
 d(\gamma)\,\kappa(\det g)=\kappa(-b_0)\,\Delta(z,\delta).
$$
In addition, [ConjugacyStatement](Conjugacy.md) supplies a rational
$\mathrm{GL}_2$ transporter $A$ from $M_d(z)$ for every matching pair.
`exists_ll_weight` takes $g=P A^{-1}$ and obtains equality of the weights
when $b_0=-1$. These identities compare the coefficients of raw orbital
integrals. They leave transport of the quotient measures separate.
