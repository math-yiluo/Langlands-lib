# Fourier coordinates and the compact height pairing

`HeightPairingQuotientStatement` gives the Fourier argument between (3) and (4) of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.1.2 p. 472. The height pairing is the bilinear one of p. 470. The result also gives the separation and compatibility with cutoffs used just after (4). This is an analytic implication for an arbitrary family of Schwartz functions. Identification of the common kernel with the orbital kernel and construction of the representation-theoretic family are separate issues.

Let $Y$ be a second countable Hausdorff smooth real manifold with finite-dimensional model space and $H:Y\to A$ a smooth height in a finite-dimensional real inner product space. Write $D$ for its compact smooth complex tests with `testTopology`. For a Schwartz function $F$ on $A$ put
\[
 C_F(X)=\int_A e^{-2\pi i\langle t,X\rangle}F(t)\,dt.
\]
Both variables use Euclidean volume. The covector attached to $t$ is $2\pi i\langle t,\cdot\rangle$.

Take any family of complex linear maps $P_i:D\to\mathcal S(A)$ with common kernel $K$. Suppose $f\mapsto C_{P_i f}(X)$ is continuous for each $i,X$. Assume `HeightModulation` for the identity projection. Thus for each $i$ and real linear form $\xi$ on $A$ there are $u\in A$ and $c\in\mathbb C$ with
\[
 c e^{2\pi i\langle u,X\rangle}= e^{i\xi(X)},\qquad
 P_i(e^{i\xi\circ H}f)(v)=c\,P_i(f)(v+u).
\]

Then $K$ is closed and stable under multiplication by $b\circ H$ for every $b\in C_c^\infty(A)$. The $P_i$ descend to linear maps $S_i$ on $D/K$. The forms $I_{i,X}(z)=C_{S_i z}(X)$ are continuous for the quotient topology and separate points. For the induced multiplier $M_b$ one has $I_{i,X}(M_b z)=b(X)I_{i,X}(z)$.

For any family $J_i\in\mathcal S(A)$, any $z\in D/K$ and any such $b$, the identities
\[
 S_i(z)(u)=\int_A C_{J_i(\cdot+u)}(X)b(X)\,dX
 \quad\text{for all }i,u
\]
are equivalent to the height identities
\[
 I_{i,X}(z)= b(X) C_{J_i}(X)\quad\text{for all }i,X.
\]
In the application, $i$ ranges over tempered representations, $u$ represents a unitary twist and $z$ is the compact class in (3). The equivalence explains why the pairing determines at most one such class.
