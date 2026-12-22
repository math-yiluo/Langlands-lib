# The pinned section and its factor set

`PinnedTitsProductStatement` specializes Langlands–Shelstad, *On the definition of transfer factors*, §2.1, Lemma 2.1.A (retained PDF pp. 8–9), to the relative Weyl action of §2.6 (pp. 18–19). This is the multiplication calculation for Kaletha, *On L-embeddings and double covers of tori over local fields*, §4.1, equation (4.1.1), p. 1252.

Take the reduced root datum of a maximal torus $T$ after base change to a finite Galois splitting field $K$. Write $Y=X_*(T_K)$ and $\widehat T=\operatorname{Hom}(Y,\mathbb C^\times)$. The target is a `Generic.MatrixLGroup` over a topological group $W$ mapping continuously onto $\operatorname{Gal}(K/F)$. The following conditions on the chosen complex dual group and its pinning enter explicitly in `IsPinnedRealization`.

* The matrix model has a `TransferFactor.IsDualSplitting` with continuous torus map $j$, simple root maps $x_i$, and locally constant matrix part $s$ of its pinned section.
* The simple representatives normalized by $x_i(1)x_{-i}(-1)x_i(1)$ and the reflection action exist uniquely and satisfy the braid relations. `HasSimpleTitsLifts` compares the two alternating words of length $\operatorname{ord}(s_i s_k)$ for each pair. These are the rank-one and rank-two inputs from the classical Tits construction of LS §2.1. This statement does not construct complex pinned groups or establish those inputs for them.
* The Weyl orbit of $j$ is Galois stable. For each $w$ there is a Weyl element $\omega$ such that conjugation by $s(w)$ takes $j(t)$ to $j(\omega^{-1}(q(w)t))$. Here $q(w)t$ denotes the transported Galois action. `weylOnDual` uses precomposition by the contravariant coweight map.

`PinnedProductLaw` requires existence and uniqueness of the representatives over all reduced words and of the function $a(w)=n(\omega_T(q(w)))$ satisfying `TransferFactor.IsGaloisWeylTwist`. It requires $a$ to be locally constant with values in the dual group and gives the product in the base gauge $p$ as

$$
(a(u)s(u))(a(v)s(v))=j(t_p(q(u),q(v)))a(uv)s(uv).
$$

Here `CoverDatum.titsValue` takes the product of $(-1)^\alpha$ over actual roots with signs $+,-,+$ at $\alpha,q(u)^{-1}\alpha,q(uv)^{-1}\alpha$. This is LS 2.1.A with the dual roots indexed by the coroots of $T$. The corresponding coroot of the dual group is $\alpha$ itself. The statement uses the root datum of the given inclusion and the Galois action of the given torus.
