# Prescribed central defect after a Weyl twist

`exists_cochain_of_twist` is a variant of the normalizer construction in
`LocalDuality.NormalizerCocycleLiftProof`. For a connected reductive group
$H$ with maximal torus $U$, the input includes a Weyl twist satisfying
[SplitsTensor](TwistCoboundary.md). Given a locally constant two-cocycle
$\alpha$ in the scheme-theoretic center of $H_K$, the conclusion gives a
locally constant cochain $n$ in $H_K(K)$ with
$$
n_\sigma\,\sigma(n_\tau)=\alpha_{\sigma,\tau}\,n_{\sigma\tau}.
$$

Choose normalizer representatives of Weyl elements. At $\sigma$ take the
$\sigma$-conjugate of the representative for $w(\sigma^{-1})$. This gives a
cochain $m$ which, followed by conjugation on the torus after the Galois
action, realizes the twisted action on cocharacters. The action is
multiplicative, so the defect $m_\sigma\sigma(m_\tau)m_{\sigma\tau}^{-1}$
centralizes the torus. By `maximalTorusCentralizer` the torus contains both
this defect and $\alpha$. The orbit maps and the Weyl cocycle are locally
constant, giving local constancy of $m$.

`correct_defect` does the remaining group calculation. Write $j$ for the
injective map from the tensor model of torus points to group points. Write
$c$ and $d$ for the preimages under $j$ of the defect and $\alpha$.
Injectivity gives local constancy. `defect_cocycle` gives the twisted
cocycle equation for $c$, and centrality makes the twisted action on $d$
agree with the original action. Split $c-d=\delta f$ and multiply $m$ on
the left by $j(-f)$. Expanding the coboundary equation shows that the new
defect is $j(d)$ as required.
