# Kottwitz–Shelstad data in image coordinates

`Langlands.Endoscopy.TwistedTransferFactor.DatumCorrespondenceStatement` states the local dual-side correspondence in a fixed matrix realization. For a central cocycle $a$, an image subgroup $C$ and a matrix $s$, the image conditions are equivalent to the existence of a unique `Data.EndoscopicDatum L a` with subgroup $C$ and twisted matrix $s\hat\theta$. The statement also gives the central adjustment to the fixed representative $a$ and identifies the two isomorphism tests.

## Coordinates

Write $t$ for `L.twist`. Suppress the inclusion of the dual group in the matrix group. In the coordinates of [Data.Basic](../Data/Basic.md), `dualTwist` takes $g$ to $tgt^{-1}$, and the action of ${}^L\theta$ fixes the Weil coordinate. Identify $\mathcal H$ with $C=\xi(\mathcal H)$ as on p. 18 of Kottwitz–Shelstad (KS). `IsDatumImage` requires $C\le{}^LG$ with a continuous homomorphic section over $W$, $s\in\hat G$ and semisimplicity of the matrix $st$. Its last two conditions are

\[
 s(tgt^{-1})s^{-1}=b(w)g\quad((g,w)\in C),\qquad
 C\cap\hat G=\{g\in\hat G:s(tgt^{-1})s^{-1}=g\}^{\circ}.
\]

Here `Intertwines` is the first equation, KS (2.1.4a), and $b=a'$ is a continuous central cocycle cohomologous to $a$. The second equation is (2.1.4b) in image coordinates, with identity component in the complex topology. In particular, the group on the left is `D.dual`. Closedness in the L-group, an explicit field of `EndoscopicDatum`, is a conclusion in the forward implication. It can be tested by dividing out the section and testing membership in the identity component of the fixed group. The section also lets one recover $b(w)$ for every $w$.

For $b(w)=a(w)z g z^{-1}g^{-1}$ with $z\in Z(\hat G)$ and $(g,w)\in{}^LG$, the adjustment replaces $s$ by $z^{-1}s$ in (2.1.4a). Only the equation is asserted for this adjusted element. `IsImageIsomorphism` is KS (2.1.5)–(2.1.6), with $xCx^{-1}=C'$ and $xs\hat\theta(x)^{-1}=zs'$ for some central $z$. Multiplying the latter equation on the right by $t$ gives the convention of `D.IsEquivalence`.

## Scope and character convention

This is a change of dual coordinates under the matrix semisimplicity convention of `Data.Basic`. Its variables range over all `TwistedMatrixLGroup` models and all topologized groups $W$. To interpret it for KS, one needs a realization of the pinned dual action and semisimplicity test, and a quasi-split $H$ with the prescribed dual group and outer action of $W_F$ as in (2.1.1)–(2.1.2). The statement does not construct these realizations or identify matrix semisimplicity with quasi-semisimplicity for arbitrary normalizing matrices. Nor does it impose the global everywhere-local equivalence relation on cocycles.

The automorphism supplies $t$. The independent character parameter supplies $a$. In the local application KS 2012 §§5.3–5.4 give $\omega(g)=\langle g,a\rangle_D$ for $\Delta_D$ and $\omega(g)=\langle g,a\rangle$ for $\Delta'$. The correspondence itself uses no pairing.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§1.1–1.2 pp. 13–15 and §2.1 pp. 17–18, (2.1.1)–(2.1.6), including the topology and identification with the image.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 p. 14, character conventions for the two corrected factors.
