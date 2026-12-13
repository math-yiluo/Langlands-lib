# Compatible Haar measures on local sheets of a split extension

Let $\pi:E\to G$ be a homomorphism with `LocalSplitData`, and give $E$ the
resulting topology. Suppose $G$ is Hausdorff, locally compact and second
countable. `KPLocalSheetMeasureStatement` says that for each Haar measure
$\nu$ on $E$ there is a Haar measure $\mu$ on $G$ such that each $x\in E$
has an open neighborhood $U$ on which $\pi$ is injective and
$\mu(\pi(J))=\nu(J)$ for every subset $J\subseteq U$. Both groups use the
Borel measurable structure.

This normalization lets a character value on the extension be tested against
small indicators using the projected volumes. `kpLocalSheetMeasure` pulls the
two Haar measures back to the open subgroup that carries the splitting. Both
maps from this subgroup are open embeddings, so the pullbacks are Haar. Haar
uniqueness gives the positive rescaling downstairs that makes them equal.
Use the left translate by $x$ of the lifted subgroup for $U$. The projection
there is injective by the splitting identity, and left invariance gives the
volume equality from the one on the subgroup.
