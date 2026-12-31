# Stability and independence of descent on stable germs

`centralizerDescent` proves `CentralizerDescentStatement` for a quasi-split
inner triplet with the [given centralizer and descent data](CentralizerDescent.md).
The argument follows Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.3.1–2, pp. 788–789, especially VII.3.2 (1)–(3).

Let $q$ be the quotient map `stable.classOf`, $U$ the functional
`stableUnipotent` for the connected centralizer of $\epsilon$, and $c$
the scalar `model.factor`. For a linear representative $L$ of stable
descent the evaluation on an ordinary test class $f$ is
$$
  \operatorname{evaluate}(L)(f) = c\,U(L(qf)).
$$
When `model.Elliptic` and `GoodLevel` both hold, `auxiliary` uses this
formula with the chosen descent. If $f$ lies in the stable kernel then
$qf=0$, so linearity of descent and of $U$ gives zero. In the other
branch `auxiliary` is identically zero. This proves stability in both
branches. Failure of either condition rules out the first branch, proving
the vanishing assertion. Since `GoodLevel` includes `Good`, this also
accounts for the extension by zero outside $S(\mathcal X)\subseteq V$
in (1).

For independence, let $L_0$ denote the chosen descent. Fix $g=qf$.
The row identities `hL g` and `D.matching g` hold simultaneously
eventually on `D.rows.near`. Both give the same ambient orbital evaluation
of $g$, so $L g-L_0 g$ belongs to `vanishing` for this filter. The
support hypothesis on $U$, membership in `geometricAt`, says that $U$ annihilates
this subspace. Thus $U(Lg)=U(L_0g)$, and multiplying by $c$ gives equality
of the two evaluations on every $f$. This argument applies to `evaluate`
itself, independently of the ellipticity and level tests. Only the descent
representative varies. The centralizer, the lift used to define $U$ and
the germ coordinates stay fixed.
