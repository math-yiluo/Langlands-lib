# Proportionality survives a regular specialization

`Langlands.Endoscopy.CoTempered.regularSpecialization` proves `RegularSpecializationStatement` of [the Aubert operator statements](AubertOperatorStatement.md). That statement is the specialization step in the proof of Proposition B.3.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, printed pp. 159–160. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

The data are families $\rho_s,\sigma_s$ of representations of $H$ on $X$ and $Y$ with $\dim X$ at most countable, and two regular families $T_s,U_s\colon X\to Y$ of linear maps. Regular means three things: each family intertwines $\rho_s$ with $\sigma_s$ for all $s$ near $0$, every coefficient $s\mapsto\varphi(T_s x)$ is continuous at $0$, and the same holds for $U_s$. Both $\rho_s$ and $\sigma_s$ are irreducible at parameters $s\ne0$ accumulating at $0$, and $U_0\ne0$. The conclusion is $T_0=c\,U_0$ for some $c\in\mathbb C$.

## Schur's lemma at one parameter

`exists_eq_smul_of_irreducible` treats one parameter. Let $\rho$ and $\sigma$ be irreducible, with $\dim X$ at most countable, and let $T,U\colon X\to Y$ intertwine them with $U\ne0$. Mathlib's `Representation.IsIrreducible.bijective_or_eq_zero` makes $U$ bijective. Then $U^{-1}T$ is a self-intertwining map of $\rho$. The countable-dimensional Schur lemma `Langlands.countableDimensionalSchur` gives $U^{-1}T=d\cdot\mathrm{id}$, so $T=d\,U$.

## Passing to the limit

Since $U_0\ne0$, the proof chooses $x_0\in X$ and a linear form $\varphi$ on $Y$ with $\varphi(U_0x_0)\ne0$. Linear forms separate points by `Module.forall_dual_apply_eq_zero_iff`. Let $F$ be the filter of punctured neighbourhoods of $0$ restricted to the parameters where $\rho_s$ and $\sigma_s$ are both irreducible. Generic irreducibility says exactly that $F$ is a proper filter (`frequently_iff_neBot`), and $F$ is finer than the neighbourhood filter of $0$. So for $s$ eventually along $F$:

- $T_s$ and $U_s$ intertwine $\rho_s$ with $\sigma_s$;
- $\rho_s$ and $\sigma_s$ are irreducible;
- $\varphi(U_sx_0)\ne0$, by continuity of this coefficient at $0$, and hence $U_s\ne0$.

Schur's lemma at one parameter then gives $d_s$ with $T_s=d_s U_s$, eventually along $F$.

Fix $x\in X$ and a linear form $\psi$ on $Y$. The functions

$$
s\mapsto\psi(T_sx)\,\varphi(U_sx_0)\qquad\text{and}\qquad s\mapsto\varphi(T_sx_0)\,\psi(U_sx)
$$

agree eventually along $F$, both being $d_s\,\psi(U_sx)\,\varphi(U_sx_0)$. Regularity makes them tend to $\psi(T_0x)\varphi(U_0x_0)$ and $\varphi(T_0x_0)\psi(U_0x)$. Limits along a proper filter are unique (`tendsto_nhds_unique`), so

$$
\psi(T_0x)\,\varphi(U_0x_0)=\varphi(T_0x_0)\,\psi(U_0x).
$$

With $c=\varphi(T_0x_0)/\varphi(U_0x_0)$, every linear form vanishes on $T_0x-c\,U_0x$. Hence $T_0=c\,U_0$.

The proof uses regularity only through the continuity at $0$ of the coefficients $s\mapsto\varphi(T_sx)$ and $s\mapsto\varphi(U_sx)$, which is what the statement assumes.
