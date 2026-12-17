# The trace of the involution on the Whittaker space

For the full orthogonal group the choice of extension matters on the outer
coset. A splitting-preserving involution $\epsilon$ normalizes the unipotent
subgroup $U$ and fixes its character $\chi$. The representation $\pi$ here
is a representation of the **full** group. The construction works for any
group with these data.

`Preserves ε U χ` requires that for every $u\in U$ there be $v\in U$ with
$\epsilon u = v\epsilon$ and $\chi(v)=\chi(u)$. This gives a linear operator
`pullback` on the space $W=\operatorname{Hom}_U(\pi,\chi)$ by
$\ell\mapsto\ell\circ\pi(\epsilon)$. Indeed, moving $u$ across $\epsilon$
replaces $u$ by $v$ with the same character. `whittakerTrace` is its complex
linear trace. We use the trace under `AtMostOne`, which requires $W$ to be a
zero space or have finite rank one. The disjunction avoids using vanishing of
`finrank` alone to recognize the zero space.

`WhittakerTraceStatement` assumes $\epsilon^2=1$ and `AtMostOne`. It states
that `ActsBy ε U χ π t` holds exactly for $t$ equal to this trace. This means
that $t=0$ when $W=0$ and $\ell\circ\pi(\epsilon)=t\ell$ for every $\ell\in W$.
On a nonzero space it also states that the trace is $1$ or $-1$. The deduction
uses the scalar description of endomorphisms of a line, the trace of the
identity and the square of the pullback. It does not select the sign or use
any component pairing. The two-dimensional case with two possible eigenspaces
is excluded.

The source of this formulation is Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.2 p. 17, Remark 1.6.2(2) p. 23 and §2.1,
Lemma 2.1.1 and Remark 2.1.2 p. 34. The trace criterion is an elementary
consequence of the action described there under the indicated dimension
hypothesis. The source is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
