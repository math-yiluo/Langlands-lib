# The scalar implication for case (a)

`jacquetStepA` proves [`JacquetStepAStatement`](JacquetStepA.md). For the
original data $X$ and the smaller data $Y$, the same sign relates the
ambient character values and the extended gamma quotients. Thus the scalar
equation (⋆) for $Y$ implies (⋆) for $X$.

Write $n=2\alpha+1$ for the GL length and $d=2x+1$, $t=2y+1$ for the
endpoints of the string over $\rho_1$. Under `JacquetAscentStatement`,
`JacquetDataA.runData` identifies the derivative, computes its parameter
and character, and proves the strict dimension decrease before using the
smaller scalar equation. In [the same module](JacquetSignProof.md),
`JacquetDataA.sign` gives $v_X=\epsilon v_Y$ for the ambient values.
Here $\epsilon$ is `jacquetSign`, equal to $-1$ exactly when
$\rho_{\rm GL}=\rho_1$, $d\le n<t$ and $n\equiv d\pmod 2$.

Write $R_X,R_Y$ for the two `StarFactors.ratio` functions.
[`JacquetGamma.Expansion.ratio`](JacquetGammaProof.md) gives
$R_X(s)=J(s)R_Y(s)$ on a punctured neighborhood of zero, where $J$ is
`jacquetProduct`. This uses `RawZetaStatement` and the first conclusion
of `JacquetZetaStatement` applied to `InitialZetaStatement`. That conclusion
identifies $J$ with the quotient of the zeta blocks of lengths $t$ and $d$
off zero. The second gives an analytic extension of the quotient taking
the value $\epsilon$ at zero.

The residual member and marked generator agree, by the two identifications in
`JacquetDataA`, so `residual_value` gives the same residual character value
$r$ on the two sides. `transfer_equation` multiplies the analytic extension
of $J$ by the one supplied by the smaller scalar equation. The product has
value $\epsilon v_Y=v_X$ for even $n$ and
$\epsilon(v_Y/r)=v_X/r$ for odd $n$. This argument never divides by $R_Y$
or evaluates a potentially singular factor at zero. It requires the marked
data and factorizations in `JacquetDataA` and leaves their construction for
specific local groups separate.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.4,
pp. 129–131, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
