# The group-theoretic core of the twisted torus transfer

This module proves three lemmas about abstract groups, in the namespace `Langlands.Stabilization.Elliptic.TwistedTorusAlgebra`. They are the group-theoretic steps of the proof of `TwistedTorusTransferStatement` in `Langlands.Stabilization.Elliptic.TwistedTorusTransferProof`. There they are applied to the points with values in $\bar F$ of a connected reductive group $G$, of its maximal central torus $Z$ and of its derived group $D$, with the Galois action of $\operatorname{Aut}(\bar F/F)$. The module imports only Mathlib.

Throughout, $P_G$, $P_Z$, $P_D$ are groups, and $\Gamma$ is an index type. The data `act`, `actZ` and `actD` are families of endomorphisms $\sigma \mapsto \sigma_G, \sigma_Z, \sigma_D$ of $P_G$, $P_Z$, $P_D$ indexed by $\Gamma$. They need not form a group action. $i : P_Z \to P_G$ and $d : P_D \to P_G$ are homomorphisms.

## `mul_pow_of_central`

If every $i(z)$ commutes with every element of $P_G$, then $(i(z)\,d(e))^m = i(z^m)\,d(e^m)$ for all $z$, $e$ and $m \in \mathbb N$. The proof is by induction on $m$.

## `stable_pow`

Assume:

- $\sigma_G(i(z)) = i(\sigma_Z(z))$ and $\sigma_G(d(e)) = d(\sigma_D(e))$ for all $\sigma$, $z$, $e$;
- every $i(z)$ is central in $P_G$, and $P_Z$ is commutative;
- every element of $P_G$ is $i(z)\,d(e)$ for some $z$ and $e$;
- $d$ is injective;
- $m \in \mathbb N$ is such that $i(z) = d(e)$ implies $z^m = 1$.

Let $y = i(z)\,d(e)$ and $\sigma \in \Gamma$. If $\sigma_G(y) = g y g^{-1}$ for some $g \in P_G$, then $\sigma_Z(z)^m = z^m$, and $\sigma_D(e^m) = e' e^m e'^{-1}$ for some $e' \in P_D$.

Proof. Write $g = i(z')\,d(e')$. Since $i(z')$ is central, $g y g^{-1} = i(z)\,d(e' e e'^{-1})$. Comparing with $\sigma_G(y) = i(\sigma_Z(z))\,d(\sigma_D(e))$ gives
$$i\bigl(\sigma_Z(z)\,z^{-1}\bigr) = d\bigl(e' e e'^{-1}\,\sigma_D(e)^{-1}\bigr),$$
so $(\sigma_Z(z)\,z^{-1})^m = 1$. As $P_Z$ is commutative, $\sigma_Z(z)^m = z^m$. Take $m$-th powers of $i(\sigma_Z(z))\,d(\sigma_D(e)) = i(z)\,d(e' e e'^{-1})$ by `mul_pow_of_central` and cancel $i(z^m) = i(\sigma_Z(z)^m)$. This gives $d(\sigma_D(e)^m) = d(e' e^m e'^{-1})$, and $d$ is injective.

## `fixed_of_regular`

Let $A$ be a commutative subgroup of $P_G$ and $w \in P_G$ an element whose centralizer lies in $A$. Let $\sigma \in \Gamma$ and $g, h \in P_G$ with $\sigma_G(w) = g w g^{-1}$ and $\sigma_G(h w h^{-1}) = h w h^{-1}$. Then $\sigma_G(h k h^{-1}) = h k h^{-1}$ for every $k \in A$ with $\sigma_G(k) = g k g^{-1}$.

Proof. Put $u = h^{-1}\,\sigma_G(h)\,g$. For every $x$ with $\sigma_G(x) = g x g^{-1}$, one has $\sigma_G(h x h^{-1}) = h\,(u x u^{-1})\,h^{-1}$. Applied to $x = w$ with the second hypothesis, this gives $u w u^{-1} = w$. So $u$ centralizes $w$ and lies in $A$. Then $u$ commutes with $k$, and the identity for $x = k$ gives the claim.

## Relation to the sources

`fixed_of_regular` is a form, on points, of the last step in the proof of Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), Lemma 2.1, printed p. 787. There, $(n_\sigma)$ represents a cocycle in the Weyl group of a maximal torus $T$, and once a conjugate $h t h^{-1}$ of a regular element $t$ of the twisted torus is rational, the fact that the centralizer of $t$ is $T$ gives the coset equation $\sigma(h)\,n_\sigma T = hT$, that is, $h^{-1}\sigma(h)\,n_\sigma \in T$: the image of $h$ in the twisted homogeneous space $G/T$ is rational. Here $g$ plays the role of $n_\sigma$ and $A$ that of $T$, and the proof shows $u = h^{-1}\,\sigma_G(h)\,g \in A$ in the same way. The conclusion drawn from it is that $h k h^{-1}$ is fixed by $\sigma$ for each $k \in A$ satisfying $\sigma_G(k) = g k g^{-1}$, not for every element of $A$. In the application these $k$ are the images $i_a(f(t))$ of rational points $t \in T(F)$, for which the comparison $\sigma_G(k) = g_\sigma k g_\sigma^{-1}$ is provided. `stable_pow` is not in Kottwitz. In the Library's proof it replaces his reduction to a simply connected semisimple group: it passes the Galois stability of a conjugacy class from $G$ to the derived group $D$, at the cost of an $m$-th power, because the decomposition $y = i(z)\,d(e)$ is unique only up to the finite group $Z \cap D$.
