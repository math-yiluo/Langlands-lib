# Reductive groups over the adele ring at almost all finite places

The signs of connected centralizers in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§5.1–6 and 9.1–2, require a product with only finitely many nontrivial factors. `AdelicReductiveModelStatement` isolates a sufficient geometric result for the finite places. Its hypothesis is a reductive group scheme $C$ over the spectrum of the full adele ring of a number field $F$.

`finiteFibre` pulls $C$ back along the evaluation at a finite place $v$. Outside a finite set of places there exists a reductive, relatively quasi-split group scheme over the completed integer ring $\mathcal O_v$ whose generic fibre is isomorphic to this evaluation. The evaluated group over $F_v$ is quasi-split.

The statement is a finite coefficient argument. A reductive model over a finitely generated subalgebra of the adeles can be evaluated integrally away from the finitely many places where some generator fails to be integral. Quasi-splitness then follows from the henselian local result for reductive groups over rings with finite residue field. The exceptional set may depend on the group scheme.
