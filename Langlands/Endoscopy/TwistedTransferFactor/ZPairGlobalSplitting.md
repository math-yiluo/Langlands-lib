# Geometric splitting for the matrix z-pair lemma

`Langlands.Endoscopy.TwistedTransferFactor.ZPairGlobalSplittingStatement` gives the pinning subgroup, finite quotient with its centre action, and splitting torus used together in `ZPairMatrixStatement`. It concerns ordinary global endoscopy over a number field $F$. It allows any Weil-type group $W$ of a `Global.Setting` with its continuous dense projection $q$ to the absolute Galois group. In particular there is no additional condition on a genuine global Weil group.

## Inputs

Let $D$ be a datum in the setting and $H$ its quasi-split realization `R`. Write $\mathcal H$ for the endoscopic extension and $K$ for the kernel of its projection $p$ to $W$. Fix a z-extension $H_1\to H$ with $H_1$ quasi-split, a Galois matrix L-group of $H_1$ with dual model `M`, and a splitting section $s$ in the sense of `Global.IsSplittingSection M s`. Pull this L-group back by $q$ to obtain $J$. Take `d : ZPair.DualRealization` for these groups over $E=\bar F$. In particular `d.i` embeds $K$ in the dual kernel of $J$.

Write $A=\pi_1(H_1)$, $B=\pi_1(H)$ for `New E z`, `Old E z` and $D(X)=\operatorname{Hom}(X,\mathbb C^\times)$ for `CentreLattice.Points X` with the topology of pointwise evaluation. The following are hypotheses.

* `d.s` is $s_W(w)=(s(q(w)),w)$, and its conjugation on the new centre `d.new` agrees with the dual Galois action on $D(A)$ (`RespectsGalois`).
* For each $w$ there is a lift $x\in\mathcal H$ whose conjugation on $K$ agrees via `d.i` with that of $s_W(w)$. This is required for all $h,k\in K$ with $xh=kx$.
* For the choice $b_0$ defining $B$, with quotient $r\colon X_*(T_{b_0})\to B$ over $E$, the matrix of `d.old` at $\chi\in D(B)$ equals `R.dualModel.embed` at $b_0$ applied to $\chi\circ r$.

## Conclusion

A `ZPair.GlobalSplitting` exists. Its subgroup $P\leq\mathcal H$ maps to $W$ by a quotient map, and every element satisfies the conjugation condition (`PreservesPinning`). Its continuous surjection $\sigma\colon W\to\Gamma$ to a finite discrete group factors by a continuous homomorphism through $q$. There is a continuous action of $\Gamma$ by group automorphisms of $D(A)$ realizing the given conjugation by $s_W$ via `d.new`. For each $\gamma$, the action is precomposition by an additive automorphism of $A$.

For a finite free integral module $N$, `SplittingTorus d P σ N` embeds $D(N)$ in the ambient dual group with its matrix topology. The torus equals its centralizer in that group. A surjection $N\to B$ induces exactly the old centre map in matrix coordinates. For $w\in\ker\sigma$ the pair $(1,w)$ belongs to the ambient L-group, and all matrices of elements of $P$ over $w$ commute with this torus.

## Origin and scope

Kottwitz and Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999), §2.2, pp. 21–23, Lemma 2.2.A, use the subgroup preserving the splitting and the action on an enclosing torus through a finite Galois group. In the ordinary case the connected centralizer has full rank. Thus a maximal torus in the old dual serves also as the enclosing torus. The finite quotient here can be obtained by killing the matrices of the ambient and target Galois sections. Over its kernel, the prescribed conjugation is trivial, so every lift satisfying it centralizes the old dual torus. Ambient self-centralization puts its matrix back in the old dual, giving a lift with identity matrix. This explains the formulation for general $W$ and the specific matrix and lattice hypotheses. Existence of the dual realization and the cohomological lifting assertion `InducedCentre.HasLift` are separate questions.
