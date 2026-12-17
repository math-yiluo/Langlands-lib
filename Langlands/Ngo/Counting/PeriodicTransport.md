# Periodic representatives of loop transporters

`Langlands.Ngo.Counting.PeriodicTransportStatement` gives a group calculation for passing from the Frobenius coboundary in the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.6 (p. 144), to a transporter over a finite unramified extension. It uses the torsion interpretation of §8.2.4 (p. 143).

Consider an equivariant embedding $i:T\hookrightarrow G$ and an equivariant surjection $\varphi:T\to P$, with $T,P$ commutative. Write $\rho,\sigma,s$ for the respective automorphisms of $T,G,P$. Assume all elements of $P$ are periodic, and for each $n>0$ and $k\in\ker\varphi$ there exists $d\in\ker\varphi$ with $k\rho^n(d)=d$.

For $g\in G$ and $z\in T$ with $g^{-1}\sigma(g)=i(z)$, the following conditions are equivalent.

* The class of $\varphi(z)$ in the coinvariants of $s$ is torsion.
* Some $g\,i(d)$ with $d\in\ker\varphi$ is fixed by a positive power of $\sigma$.

Indeed, a norm-one lift of $\varphi(z)$ differs from $z$ by an integral Lang coboundary. Changing $g$ on the right realizes that lift. Conversely a periodic transporter gives a norm-one lift. In the intended application $T$ is the loop centralizer, so the correction preserves the endpoint of the transporter. Identifying periodic elements of the ambient group with unramified points is a separate input.
