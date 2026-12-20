# A stable recursion with integral models

This specialization of [paired stable normalization](PairedStableNormalization.md)
uses the Lie integrals of Halleck-Dubé, Definitions 16.1 and 16.5
(pp. 149 and 152), with the torus convention of Remark 17.7 (p. 173).
The reference mass comes from Waldspurger, *Endoscopie et changement de
caractéristique*, §§2.2–2.3 and Lemma 3.1.1 (1).

Fix a nonarchimedean local field $F$, an affine torus $T$ and character
coordinates $e$ on $T$. At each node of a stable tower, `ModelNode T`
specifies a connected reductive group $G$, an integral model, a finite
family $x_c$ of rational Lie elements with closed stabilizers, and closed
embeddings $j_c:T\to G$ representing their scheme centralizers. It also
gives the finite set indexing the vertices, the projected vertices on
each quotient and a real vector space with additive Haar measure.
`ModelNode.data` uses `RationalLie.ofModel`, so the action is the
adjoint action, the test is the model Lie lattice and the ambient
measure gives mass one to the integral points.

`ModelNode.Realized` says that the ambient group of rational points is
Hausdorff, its specified measure is regular and right invariant, and there
is a unique family of topological group identifications from $T(F)$ to
the rational stabilizers inducing the maps $j_c$ on points.
`modelTower` uses these identifications in `TorusLieTower`.

`ModelTowerStatement` asserts realization at all nodes. It also gives
existence and uniqueness of the compatible stabilizer and quotient
measures subject to `ModelNode.Normalized`, the volume test
$$
  dt_c\big(j_c(T(F)_{0+})\big)
       = q^{-\dim(X^*(T)_{\mathbb Q}^{I_F})/2}
$$
at every node and class. For any reduction Haar measure on $T(F)$,
the vectors evaluated by `modelTower` with that measure are exactly
the vectors obtained by stable subtraction using measures satisfying
these tests. The statement does not require choices of Haar measures on
the individual stabilizers as input.

The finite representatives, vertices and stable tower are supplied data.
Checking that they index the requisite rational classes, give Arthur's
vertices and implement the intended endoscopic subtraction is separate.
