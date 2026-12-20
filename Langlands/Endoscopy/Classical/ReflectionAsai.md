# Signed tensor induction on a quadratic Weil tower

Let $E/F$ be quadratic and let $w$ be a base Weil element outside the
subgroup for $E$. For a $k$-dimensional parameter $\phi$ over $E$ and
residual unitary dimension $n$, `Tower.asaiL n h w hw φ` is the pure
parameter over $F$, of dimension $k^2$. Here `h` records the degree and
`hw` records the coset. Both Weil groups are taken in the common closure.

Put $t=(w,1)$ and write $g$ for $\phi$ transported by `Tower.project`
to the index-two subgroup $H$ of the full Langlands group. Under row-major
coordinates `flatten k k`, `asaiL_act` gives the action on square matrices

$$
 Z \longmapsto
 \begin{cases}
 g(x) Z g(txt^{-1})^{\mathsf T} & x\in H,\\
 g(xt^{-1}) (\delta Z^{\mathsf T}) g(tx)^{\mathsf T} & x\notin H.
 \end{cases}
$$

Here $\delta=-(\mathrm{pinned}\ n).\varepsilon=-(-1)^{n+1}$.
Since the full unitary dimension is $n+2k$, the sign gives Asai plus in
even dimension and Asai minus in odd dimension. No positivity assumption
on either dimension is used.

The homomorphism is obtained from `Unitary.Cocycle.pureRep` using the
canonical section of the semidirect product. The first coordinate of
`Unitary.ofSection` recovers $g$, so the formula uses no residual parameter.
On the open subgroup it agrees with the tensor of $\phi$ and its conjugate
by $w$, with unchanged Deligne variable. The subgroup contains every square.
`isL_of_squares` therefore gives semisimplicity, continuity on the Weil
group and algebraicity on the Deligne group.

For a continuous base character $\chi$, `restrictChar` restricts it to the
extension. In both rows of the action the two character values multiply
to $\chi(x)^2$, where the character ignores the Deligne variable. Thus
`asaiL_twist` identifies the twist by the restricted character with a twist
of the output by $\chi^2$. On the Deligne factor `asaiL_deligne` identifies
the matrices with those of $\phi\otimes\phi$. Differentiation on the upper
root subgroup gives `asaiL_monodromy`, the action $Z\mapsto NZ+ZN^{\mathsf T}$
for $N$ the monodromy of $\phi$. It is unchanged by the twist.

## Source

The pure factor and sign are derived from Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 p. 25, §2.2 pp. 39–40 and A.5 pp. 147–148. The subgroup descent,
character calculation and differentiation verify the parameter internally.
