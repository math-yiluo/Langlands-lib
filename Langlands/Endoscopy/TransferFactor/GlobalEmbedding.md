# Admissible embeddings over a number field and adelic images

The source is Langlands and Shelstad, *On the definition of transfer factors*,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§§1.2–1.3, 6.2 and 6.3, especially the equivalent criterion after (6.3.1)
and the definition of $d$ after (6.3.2). The namespace is
`Langlands.Endoscopy.TransferFactor.Global`.

`TransferData` uses `Data.GlobalStandardEndoscopicDatum` for an ordinary
endoscopic datum. The local maps into the global Weil group are indexed by all
places of $F$. The endoscopic cocycle is locally cohomologous to the trivial
one, and the matrix inclusion realizes the dual embedding. The Weil groups and
localization maps are parameters. The projection to the absolute Galois group
is required to be continuous with dense image. The structure does not
axiomatize a Weil group or assert the arithmetic properties of the maps.

`IsLGroupSplitting`, `IsEndoscopicGroup` and `IsCompatibleDualTori` from
`TransferFactor.EndoscopicGroup` relate the dual groups to rational splittings
of the quasi-split groups $G^*$ and $H$ and identify the two pinned dual tori.
`TorusImage E γH` specifies maximal $F$-tori $T_H,T$, an $F$-isomorphism
$f:T_H\to T$ satisfying `IsAdmissibleEmbedding` for these data, and a point
$t\in T_H(F)$ giving $\gamma_H$ in $H(F)$. `image` is $f(t)$ in $T(F)$.
`Strong` tests both $\gamma_H$ and the element $\gamma$ of $G^*(F)$ given by
$f(t)$ using `TransferFactor.IsStronglyRegularPoint`. This requires the full
centralizer on algebraic closure points to be the points of a maximal torus.

`IsAdelicImage p E γH δ` is restricted to this strongly $G$-regular locus. It
requires some such rational embedding with
$$
 h\psi(\delta)h^{-1}=\gamma,\qquad
 h\in G^*_{sc}(\overline F\otimes_F\mathbb A_F),
$$
where the action uses the covering map. This uses `GlobalInvariant` and the
second characterization in §6.3. No equivalence proof with placewise
conjugacy is asserted here.

`TorusImage.IsDual` selects an embedding $e:\widehat T\to\widehat H$
induced by $f$ and a conjugation of the pinned torus of $H$ to $T_H$.
`HasDValue p E γH δ d` allows any such choices. It requires `HasDValueAt`
with $s_T=e^{-1}(s)$, hence the adelic Tate–Nakayama value
$d=\langle\mu_T,s_T\rangle$ with restriction to the simply connected
preimage torus understood. `HasDValue.image` extracts the required conjugator
from the cocycle representative. It does not require uniqueness of the value.
