# Matching signed roots under rational pullback

`Langlands.Ngo.Nonstandard.rootScaling` proves [RootScalingStatement](RootScaling.md)
for every rational isogeny of [based root data](../../Endoscopy/Nonstandard/PairedRootData.md).
Write $f=\psi^*:X_{B,\mathbf Q}\to X_{A,\mathbf Q}$ for `ψ.pull` and
$\alpha_i,\beta_j$ for the roots of $A,B$, respectively. We use the same
symbols for their images under $x\mapsto 1\otimes x$. This map is injective
by `Module.Flat.tensorProduct_mk_injective`, since the character lattice is
free over $\mathbf Z$ and $\mathbf Z$ acts faithfully on $\mathbf Q$.
In particular a root stays nonzero.

## From lines to signed roots

In either datum suppose $\alpha_i=q\alpha_k$ in the rational space with
$q=a/b>0$ in lowest terms. Clearing denominators and using injectivity gives
$b\alpha_i-a\alpha_k=0$ in the integral lattice. Since $b\ne0$, the two
roots are linearly dependent over $\mathbf Z$. By
`RootPairing.IsReduced.eq_or_eq_neg` they agree up to sign. The negative
sign would give $q=-1$ by cancellation against a nonzero vector. Thus the
roots agree and injectivity of the root indexing gives $i=k$. This proves
`eq_of_pos_smul`.

For each $j$, `ψ.roots` supplies an $i$ with
$\mathbf Q f(\beta_j)=\mathbf Q\alpha_i$. The scalar expressing
$f(\beta_j)$ in terms of $\alpha_i$ is nonzero. If it is negative,
`RootPairing.neg_root_mem` supplies the opposite root and we negate the
scalar. Thus `positive_match` yields choices $\sigma(j)$ and $q_j>0$ with
$f(\beta_j)=q_j\alpha_{\sigma(j)}$.

Mapping both sets of lines under $f^{-1}$ gives `carries_inverse`. The same
construction gives $f^{-1}(\alpha_i)=r_i\beta_{\tau(i)}$ with $r_i>0$.
Composing gives
$$
 \beta_j=q_jr_{\sigma(j)}\beta_{\tau(\sigma(j))},\qquad
 \alpha_i=r_iq_{\tau(i)}\alpha_{\sigma(\tau(i))}.
$$
Both coefficients are positive, so `eq_of_pos_smul` proves both inverse
identities. All choices are indexed by roots, which also covers empty root
systems.

## Divisibility in both directions

`denominator_bound` extends the integral functional
$x\mapsto\langle x,\alpha_i^\vee\rangle$ to the rational character space
by `LinearMap.liftBaseChange`. It takes the value $2$ on $\alpha_i$.
Consequently $n(q\alpha_i)=1\otimes x$ implies
$$
 q(2n)=\langle x,\alpha_i^\vee\rangle\in\mathbf Z.
$$
If $qm=z$ with $m$ a positive integer and $z$ integral, `Rat.den_dvd`
applied to $z/m$ gives $\operatorname{den}(q)\mid m$. The same divisibility
holds for $m=0$ since every integer divides zero.

`ScalesRoot.bounds` applies this calculation with $m=2n$ first to
$f(\beta_j)=q\alpha_i$, then to $f^{-1}(\alpha_i)=q^{-1}\beta_j$ using
the coroot of $\beta_j$. Since $q>0$, `Rat.den_inv_of_ne_zero` identifies
the second denominator with $|\operatorname{num}(q)|$. These are the two
implications in `RootScaleBounds`, with no prime or primitivity hypothesis.
