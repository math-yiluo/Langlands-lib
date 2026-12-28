# Reconstructing the determinant involution from connected fibres

[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Remark 1.6.2, pp. 22–23](https://arxiv.org/abs/2410.13504v3) relate the packets for the full and connected even orthogonal groups by restricting the pairing and taking determinant orbits. This module gives a finite converse criterion using the data of [connected fibres](ConnectedFibres.md). It assumes the fibres have already been identified. It does not establish the restriction of representations or a trace identity.

For a fixed `OrbitFibres` presentation, `mate` takes an occurrence to the unique occurrence in the same fibre with the determinant-twisted label. Existence follows from closure and uniqueness from label injectivity within that fibre. Applying this twice recovers the original occurrence, so `swap` is a permutation. Its restriction to the occurrences over a label gives a bijection with those over its twist, proving `multiplicity` even when an orbit occurs repeatedly.

Write $D$ for the determinant with values in $\mathbb Z/2$ and $\chi_j$ for the character of occurrence $j$ pulled back to the group of signs. The connected presentation gives $\chi_{j'}(x)=\chi_j(x)$ for $D(x)=0$, with $j'$ the mate. If an odd sign exists, `Separates` asks for one odd sign $t$ such that $\chi_{j'}(t)\ne\chi_j(t)$ for every $j$. This rules out singleton fibres in that case. Each value squares to one, so the two values at $t$ are opposite. For every other odd $s$, applying the even equality at $s+t$ and cancelling gives

$$\chi_{j'}(s)=(-1)^{D(s)}\chi_j(s).$$

When $D$ is zero the connected equality suffices. Thus `action` gives a full packet action with involutive permutation. The construction requires no constancy across distinct copies of a label.

For the converse, suppose the pairing is constant on each full label. Any packet action then has the same effect on characters as `mate`, since the image labels agree. Hence every odd sign separates the mates. For an even orthogonal parameter and a fixed presentation of the connected group, `action_iff` combines this fact with `ofAction` to characterize existence of a packet action by existence of fibres satisfying `Separates`.
