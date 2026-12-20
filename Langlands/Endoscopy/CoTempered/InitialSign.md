# Initial sign comparison for the scalar equation

`InitialSignStatement` isolates the finite character calculation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). See Corollary 6.5.2, pp. 118–119, Lemmas 7.1.2–3, pp. 120–122, Lemma 7.2.2(1),(3), pp. 122–124 and the conclusion of §7.3 on pp. 128–129. The derivative criteria are Theorems C.4.3–4 and Corollary C.4.5, pp. 174–176.

For a multiset $\phi_0$ of blocks $(c,d)$ with Weil class $c$ and length $d$, write $b=\rho_{\rm GL}$ and $n=2\alpha+1$. The quantity `initialSign φ₀ b n` is the product, with multiplicities, of `blockSign n d` over all occurrences with $c=b$. Thus other Weil classes contribute one. The analytic reduction to this product uses the multiplicity of the trivial class in the tensor spectrum and the computation in [InitialZeta](InitialZeta.md).

* If every length over $b$ has parity opposite to $n$, the product is one. This covers the other type and includes the empty product.
* For the same type, use `Setting`, `DerivativeSystem.Criterion` and `Setting.Inputs` of [NeighborSign](NeighborSign.md). `Setting.initialBlocks` requires multiplicity at most one and vanishing of the full derivative of the tempered dual $\widehat\pi_0$ at each present block of length $d\ge2$. These are the inputs from almost supercuspidality. A positive derivative of order $k-1$ would survive at multiplicity $k>1$ if the full derivative vanished, by Theorem C.4.4. No multiplicity bound is imposed at length one.

The conclusions include existence of each predecessor at $d>2$ with opposite co-tempered pairing, and value $-1$ at length two when present. For a highly non-tempered summand $\pi$, let $d_0$ be `Setting.initialTop`, the largest length over $b$ in the **full** parameter $\phi=\phi_0+2(b,n)$. Write $m_1$ for the multiplicity of $(b,1)$ in $\phi_0$ and $g(d)$ for the generator value at $(b,d)$ of $\widehat\pi$. At odd $n$, the two character formulas on p. 124 give the expression

$$R=-(-1)^{m_1+2}\begin{cases}
g(1)&(b,1)\in\phi_0,\\
g(d_0)&(b,1)\notin\phi_0.
\end{cases}$$

`Setting.initialResidual` denotes this expression. The statement identifies $R$ with the co-tempered character of $\pi$ at $e(b,1,d_0)$ for odd $n$. For $P=\langle s_u,\pi\rangle_\psi$ it gives the product as $P$ for even $n$ and $P/R$ for odd $n$. This uses the residual character only in the odd case, as in (⋆).

The representation-theoretic inputs include proving `initialBlocks` from normalized Jacquet modules and realizing $R$ as the character of the tempered factor of the chosen standard module, via the intermediate member $\widehat\pi'$ of pp. 123–124. Neither this realization nor the gamma factor expansion is asserted by the finite statement.
