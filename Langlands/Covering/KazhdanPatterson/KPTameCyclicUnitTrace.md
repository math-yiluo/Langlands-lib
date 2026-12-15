# Unit traces for cyclic induction from rank greater than one

`KPTameCyclicUnitTrace` concerns a cyclic extension $E/F$ of characteristic-zero nonarchimedean local fields of degree $d$, with the generator, norm character, basis and scalar data of `IsKappaLift`. Let $\tau$ be an irreducible square-integrable representation of $\mathrm{GL}_m(E)$ with $m>1$, and let $\pi$ be an irreducible admissible generic $\kappa$-lift on $\mathrm{GL}_{md}(F)$ with intertwiner $A$ and constant $c$. For arbitrary Haar measures, the twisted trace of the integral subgroup indicator on $\pi$ equals $c$ times the ordinary trace of the corresponding indicator on $\tau$.

`kpTameCyclicUnitTrace` derives the identity from the self-pair polynomial formula for cyclic induction. It applies `cyclicInductionKappaLiftSelfPairLFactor_of_globalization` with weak induction globalization and temperedness of lifts of discrete series. This gives

$$P(X)=\prod_{k=0}^{d-1}Q_k(X^a), \qquad q_E=q_F^a,$$

where $P$ is the polynomial for $\pi$ paired with its smooth dual and $Q_k$ pairs $\tau$ with the smooth dual of its $k$-th Galois conjugate. Each conjugate is again irreducible and square integrable. By `kpDiscretePairPole` each $Q_k$ has multiplicity at most one at $1$. Since $q_E>1$, the exponent $a$ is positive. Substitution by $X^a$ preserves this multiplicity, and the product is nonzero, so $P$ has multiplicity at most $d$.

By `kpSphericalSelfPole`, a nonzero spherical vector for $\pi$ would give multiplicity at least $md>d$. For $\tau$ it would give multiplicity at least $m>1$ for $Q_0$, since the zeroth conjugate is $\tau$ itself. Thus both fixed spaces vanish. The integral subgroup indicator is bi-invariant, so its integrated action takes values in the fixed space. This makes both operators zero, including after composition with $A$, proving the trace equality.
