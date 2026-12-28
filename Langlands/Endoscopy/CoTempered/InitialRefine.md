# One refinement of the Jacquet flag

`InitialRefineStatement` constructs an `InitialFlag.Step` using the residual Jacquet module. This supplies the individual columns and detection required by the flag argument for the ordered standard module of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. It is a derived result. Assume `StarCuspidalSliceStatement`, `StarProductQuotientStatement` and `StarTensorLabelsStatement`.

Take an actual Jacquet table $D,N$ over a local field $E$, a line $b$ of positive rank $n$ and an index $d$ with $\rho=D.\mathrm{seg}(b,d)$ irreducible supercuspidal. Fix stages $A,Z$ with $Z.M$ a Hausdorff totally disconnected topological group, and a chosen table Levi $L$ from $A.H$ to $Z.H$ of rank $n$. Take a functor $F$ between the corresponding smooth complex representation categories that preserves finite length and short exact sequences of finite-length objects. Assume $Z.X\simeq F(A.X)$ with $Z.X$ admissible.

Let $G$ be a Hausdorff locally compact totally disconnected topological group carrying the fixed admissible simple smooth representation $\xi$ of the preceding factors. Require product charts
$$
e:Z.M\simeq G\times L.M,\qquad f:Z.M\simeq\mathrm{GL}_n(E)\times H
$$
with $H$ a local group and $e(f^{-1}(a,1))=(1,L.\mathrm{equiv}^{-1}(a,1))$ for every $a$ in the GL factor. Write $U(X)=e^*(\xi\boxtimes X)$.

* For each input label $\pi$ at $A.H$, the normalized Jacquet module $J_\pi$ of its table model along $L$ has finite length and is admissible. Assume $F(A.\mathrm{model}(\pi))\simeq U(J_\pi)$.
* For each output label $\tau$ at $Z.H$, assume $Z.\mathrm{model}(\tau)\simeq U(L.\mathrm{equiv}^*(\rho\boxtimes\tau))$ using the chosen model of $\tau$.

Then the type of steps from $A$ to $Z$ for $D,b,N(b,d)$ is inhabited. In particular the individual column requirements follow from the given representation isomorphisms and actual counts. The statement leaves the geometric comparisons and functorial hypotheses explicit.
