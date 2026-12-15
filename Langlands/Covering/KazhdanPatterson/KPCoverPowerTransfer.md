# Simultaneous transfer along lifted powers

`KPCoverPowerMatch` expresses a local comparison at an element $x$ of a finite dimensional algebra over a nonarchimedean local field $F$. For a unit $z$ with value $x$ such that $x$ and $x^n$ are regular, there must exist a Schwartz–Bruhat test $g$ on the algebra with two properties.

* On conjugates of $x^n$, its values are those of the given covering test $\varphi$ on the corresponding conjugates of the chosen lift $p(z)$.
* `KPOrbitalMatchVia` for the identity algebra map equates the orbital distributions of $f$ at $x$ and $g$ at $x^n$, each scaled by `kpLieDelta`. The identification of centralizers fixes the underlying units, and the quotient measures use compatible Haar measures.

`kpCoverPowerTransfer` constructs **one** $f$ supported on units that works for every $x$. The auxiliary $g$ may vary with $x$. Here $F$ has characteristic zero, the algebra is a nontrivial split endomorphism algebra of degree at most $r$, and the hypotheses include `KPMezoAssumptionOne`, a primitive $n$th root of unity, $n\ne 0$ in $F$, and a central coefficient group killed by $n$. The lift of the power map must be continuous for the specified local splitting topology and equivariant under conjugation.

This is a consequence of `kpCoverPowerGerm`, `kpPowerDomain_nonempty` and `KPOrbitCondition.patch`. Project the compact support of $\varphi$ to the algebra and choose an invariant clopen domain of units containing all its roots and admitting compact representatives. At each semisimple element of this domain the squarefree minimal polynomial of left multiplication also annihilates its image in the endomorphism algebra. Thus the germ theorem applies. Openness of the units embedding gives an ambient neighborhood. Equivariance transports the comparison under conjugation, and `KPOrbitalMatchVia.congr_root` allows the root test to change off the orbit, so the patching theorem applies.

Outside the domain the entire root orbit misses the support of $f$. Every conjugate of the lifted power misses the support of $\varphi$ by the choice of domain. The zero power test suffices there since the centralizer of the regular power is commutative and hence fixes the root.
