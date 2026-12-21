# Transfer on the enlarged set of Hecke classes

Arthur, *The endoscopic classification of representations*, §3.2, p. 134, and §3.3, pp. 138–141, uses an auxiliary datum $(\widetilde G',\widetilde\xi')$ for an endoscopic group $G'$. The unramified correspondence gives a map
$$
C_A(\widetilde G',\widetilde\chi')\longrightarrow C_A(G,\chi).
$$
The set on the right allows all compatible classes because an automorphic origin for the image is unnecessary. `HeckeTransfer.transfer` consists of this map and a characterization of its graph.

## Local inputs

Use the unramified coordinates of `Langlands.Stabilization.Global.HeckeClass` and write $J=\widetilde G'$. Away from a fixed finite set, `FrobeniusEmbedding` specifies the endoscopic subgroup $\mathcal G'\subset {}^LG$ of `EndoscopicDatum` and the continuous embedding $\widetilde\xi':\mathcal G'\to{}^LJ$ over the unramified Weil quotient. The value of the ambient cocycle at Frobenius must be the prescribed character twist. `Matches` for local classes means there is an element $x\in\mathcal G'$ over Frobenius whose images $\widetilde\xi'(x)$ and $x$ represent the two semisimple dual orbits. In particular the auxiliary embedding is used in its given direction.

`HeckeTransfer` takes the following data from unramified endoscopy. Identifying these local data with the localizations of a given global datum is an input to its application.

* For each ambient basis test $1_{K_v g K_v}$, `pull` describes a transferred spherical test by finitely many coefficients on double cosets of $J$. Distinct indices for the same double coset are harmless. `satake` requires the transform identity on matching classes from p. 141.
* `CentreExtension` is the full central character extending the one prescribed on the central subgroup and trivial on rational elements. `Agrees` is the local central scalar condition of `Family.Compatible`. The central character compatibility of the auxiliary datum is required in `central`. For each such extension on $J$ there is one on $G$ such that, almost everywhere, every local orbit with the former scalar admits a matching orbit with the latter scalar. The exceptional set can depend on the extension.

These inputs concern the auxiliary datum and local characters. No transfer of global automorphic representations is assumed.

## Passage to classes

`HeckeTransfer.Matches` imposes local matching almost everywhere and `Related` asks for representatives with that property. For existence choose a representative on $J$ and a central extension witnessing its compatibility. Enlarge its exceptional set by the bad places and the finite set outside which the local existence condition applies with the required central scalar. Choosing the corresponding local orbits gives a family on $G$ compatible with the new central extension.

For uniqueness take two such pairs of representatives over the same source class. Outside a finite union the source orbits agree and both pairs match. On every ambient double coset the two target characters have the same value, obtained by evaluation of the same transferred test on the common source orbit. Separation in `HeckeSpectrum` then gives equality of target orbits at these places. The quotient identifies the target families, independently of the levels, lifts and central extensions. The defining graph equivalence of `transfer` records this independence.
