# Global root data and their local components

The reference is Langlands and Shelstad, *On the definition of transfer factors*,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§§2.2, 2.3.5, 2.5 (i)–(iii), 2.6.5, 6.2 and the proof for $\Delta_{II}$ in §6.4.
All names below are in `Langlands.Endoscopy.TransferFactor.Global` unless otherwise indicated.

Let $L/F$ be a finite Galois splitting field of number fields. Take the lattice
$X=X^*(T_L)$ with its action $\rho$ of $\Gamma=\operatorname{Gal}(L/F)$ and a
finite Galois root set $R$ as in `TransferFactor.Toral`. The definitions work
on any such additive group with an action. The root-field interpretations use
Galois descent and require a Galois extension. The functions themselves also
make sense for more general extensions.

`Places` and `Completion` use the infinite places and the height-one primes,
with their actual completions. `Above F L v` records a place $w$ of $L$,
a continuous $F_v$-algebra structure on $L_w$ extending $F\to L$ and a
restriction homomorphism $\Gamma_v\to\Gamma$ compatible with evaluation on
$L$. Thus `localAction` acts on the same lattice via restriction.
`IsGlobalADatum` uses `TransferFactor.IsADatum` over $L/F$, so
$a_{\sigma\alpha}=\sigma a_\alpha$ and $a_{-\alpha}=-a_\alpha$.
`localA` and `localPoint` apply $L\hookrightarrow L_w$ to these entries and
to the values of the characters on a rational torus point.

## Characters

Write $J_M$ for the idèles of $M$. The groups $J_{F_\alpha}$ and
$J_{F_{\pm\alpha}}$ are realized inside $J_L$ as the fixed points for the
stabilizers of $\alpha$ and $\{\alpha,-\alpha\}$ respectively. `RootIdele`
and `PairIdele` test these conditions using the idèle action of
`Langlands.ClassFieldTheory.Global.relativeIdeleAut`. The diagonal map is
`Langlands.Global.diagonalUnits`.

`IsGlobalChiDatum` records a continuous multiplicative character to
$\mathbb C^\times$ on each $J_{F_\alpha}$ trivial on the principal idèles of
$F_\alpha$. It therefore describes a character of the idèle class group. The
extension of each function to the rest of $J_L$ is unused. The required equations are
$\chi_{\sigma\alpha}(\sigma x)=\chi_\alpha(x)$ and
$\chi_{-\alpha}(x)=\chi_\alpha(x)^{-1}$. For a symmetric root the restriction
to $J_{F_{\pm\alpha}}$ is quadratic with kernel the preimage of the class norm
group. `IsRootClassNorm` tests precisely
$$x=t y\tau(y),\qquad t\in F_{\pm\alpha}^\times,\quad y\in J_{F_\alpha},\quad
\tau\alpha=-\alpha.$$
The factor $t$ matters because the norm is taken on classes.

## The local components

`IsChiLocalization` specifies the local characters in restricted tensor
product form. They satisfy the local `TransferFactor.IsChiDatum` and
`IsContinuousChiDatum` conditions of §2.5. For **every** $x\in J_{F_\alpha}$
their values give
$$\chi_\alpha(x)=\prod_v\prod_{Q\in\Gamma_v\backslash(\Gamma\alpha)}
\chi^{(v)}_{\beta_Q}\big((\sigma_Q x)_w\big),\qquad
\beta_Q\in Q,\quad \sigma_Q\alpha=\beta_Q.$$
The outer product has only finitely many terms different from one. This is
the character decomposition on $F_\alpha\otimes_F F_v$ in LS §6.4. Restriction
to an idèle supported at the selected place gives the component of §2.6.5.
`componentProduct` computes the inner product. `coordinate` projects at $w$,
`Quotient.out` chooses $\beta_Q$, and `transporter` chooses $\sigma_Q$.
Indeed the local orbits inside the global orbit are the double cosets
$\Gamma_v\backslash\Gamma/\Gamma_\alpha$. A different transporter for the
same representative differs on the right by an element fixing $x$.
This formulation takes a global character together with its components as
data. It does not assert existence of characters or compute any transfer factor.
