# Power transfer on the locus admitting polynomial roots

Let $R$ be a nonzero finite-dimensional semisimple algebra over a characteristic-zero nonarchimedean local field $F$ with a primitive $n$th root of unity, $n>0$. Fix a locally split central extension of $R^\times$ by an abelian group killed by $n$, its projection $\pi$, a Haar measure on $R^\times$, and a lift $p$ of the $n$th power map equivariant under conjugation. For a Schwartz–Bruhat function $\varphi$ on the extension let $Z$ be the closure in $R$ of all conjugates of $\pi(\operatorname{supp}\varphi)$.

`kpPolynomialDomainTransfer` proves `KPPolynomialDomainTransferStatement`. At each $s\in R^\times$ semisimple in the left regular representation with $s^n\in Z$, assume

* some $w\in F[s^n]$ satisfies $w^n=s^n$,
* $p$ tends to a lift of $s^n$ as $z$ tends to $s$ through elements with regular $n$th power.

Then a single Schwartz–Bruhat function on $R$, supported in $R^\times$, gives `KPCoverPowerMatch` with $\varphi$ at every point. This condition matches orbital integrals at regular units with regular power using the Lie discriminant normalization.

This internal localization of the power transfer argument uses `kpCyclicProjector_spec` for $sw^{-1}$, whose $n$th power is one. Inside the centralizer of $s^n$ every element commutes with $w$, so centralizing $s$ amounts to centralizing the cyclic projectors. `kpPolynomialCentralizer_induction` thus gives descent by successive idempotents. A polynomial representing $w^{-1}$ translates the invariant section near one to a section near $s^n$. The section's uniform test construction and `kpUniformPowerGerm_of_descent` then give `kpPolynomialPowerGerm` using the assumed limit.

The proof patches these germs on a power domain containing all roots above the projected closed support. Near semisimple elements whose powers avoid $Z$, continuity of the power map allows the zero test. Outside the domain both tests vanish on the corresponding orbits by stability and the support condition.
