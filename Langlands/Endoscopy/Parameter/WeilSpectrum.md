# The Weil spectrum of a conjugate tensor product

`WeilSpectrumStatement` gives the properties of the Frobenius eigenvalues of ${}^c\sigma\otimes\rho$ that §§7.3–7.6 use. Here $\sigma$ and $\rho$ are representations of $W_E$.

## Hypotheses

`lift` is either absent, for the untwisted case, or a `QuadraticWeilLift`, for $[E:F]=2$. The conjugate ${}^c\sigma$ is `σ` itself in the first case and `s.conjugateL σ` in the second. Both $\sigma$ and $\rho$ are L-parameters that are trivial on the Deligne $\mathrm{SL}_2$ and bounded on the Weil group (`TemperedL`). Both are conjugate-self-dual for the conjugation data `s.lData`, or self-dual when there is no lift (`IsConjugateSelfDual`).

## Conclusions

Let $Z$ be `weilSpectrum` of `tensorL (ᶜσ) ρ`. This is the multiset of eigenvalues, with multiplicity, of the chosen geometric Frobenius on the inertia invariants. The monodromy is zero here, so its kernel is the whole space. Then:

1. every $z\in Z$ has $|z|=1$;
2. $Z$ is closed under $z\mapsto z^{-1}$ with multiplicities;
3. if $\sigma$ and $\rho$ are irreducible as representations of $W_E$, the multiplicity of $1$ in $Z$ is $1$ when there is an invertible intertwiner from $\sigma$ to $\rho$ on $W_E$, and $0$ otherwise.

Writing $z=q_E^{-\mu}$, $Z$ corresponds to the multiset $X({}^c\rho_{\mathrm{GL}}\otimes\rho_i)$ of the source. Item 1 says that every $\mu$ has real part $0$. Item 2 is the symmetry $\mu\leftrightarrow-\mu$. Item 3 says that $0$ occurs, with multiplicity one, exactly when $\rho_i\cong\rho_{\mathrm{GL}}$.

## Mathematical justification

Bounded image gives unit eigenvalues. The two conjugate-self-dualities give $({}^c\sigma\otimes\rho)^\vee\cong{}^c({}^c\sigma\otimes\rho)$, and conjugation does not change the spectrum, so $Z^{-1}=Z$ (compare $X({}^c\phi)=X(\phi)$ in Appendix A.1). Assume $\sigma$ and $\rho$ are irreducible. Since ${}^c\sigma\cong\sigma^\vee$, the eigenvalue-$1$ space of Frobenius on the inertia invariants is $\mathrm{Hom}_{W_E}(\sigma,\rho)$. Frobenius acts semisimply there, and Schur's lemma gives the multiplicity.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See §7.3 p. 128 for the symmetry of $X({}^c\rho_{\mathrm{GL}}\otimes\rho_i)$ and the occurrence of $0$ with multiplicity one, and Appendix A.1 pp. 137–138 for $X(\phi)$ and $X({}^c\phi)=X(\phi)$.
