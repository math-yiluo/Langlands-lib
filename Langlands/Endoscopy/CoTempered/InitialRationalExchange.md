# Rank-one Aubert exchange on a connected group

`InitialRationalExchangeStatement` concerns a connected local group in the
sense that every point belongs to `L.identity`. A rational chart identifies
its points with the rational points of a connected reductive group over a
nonarchimedean local field. Use the standard parabolics, Haar measure and
normalized induction of this chart.

Let $J$ be maximal proper standard and $\sigma$ an irreducible cuspidal
representation of its Levi. Suppose that in the exact Grothendieck group
of the rational points

$$
[i_J\sigma]=[\pi]+[\tau],
$$

where the two irreducible labels are pulled back through the chart.
Then the positive Aubert dual defined by `D.atGroup e hc` sends $\pi$ to
$\tau$ and $\tau$ to $\pi$. The hypothesis concerns the class of the
induced representation. It requires neither a splitting nor a choice of
which constituent is a submodule. The assertion supplies no identification
of a packet induction with $i_J\sigma$ and makes no claim for a
disconnected group.

This is a derived application of Aubert, *Dualité dans le groupe de
Grothendieck de la catégorie des représentations lisses de longueur finie
d'un groupe réductif p-adique*, Corollaire 1.10(b), p. 2183,
`aubert-1995-duality`, SHA-256
`57af9c46769f6edd8e142ddaf465e89acfa2f2147db222d26879a28a06df9693`.
The two names let one use the exchange after recognizing the constituents
in an isolated pair. This is the rank-one issue in the proof of
Atobe–Mínguez, *The explicit Zelevinsky–Aubert duality*, Proposition 5.4,
p. 398, `atobe-minguez-explicit-zelevinsky-aubert-2023`, SHA-256
`48d41b735f02b8c4ae35e0ea9447ccb5070dcc2c79c8dc153b272d5548f9e9c2`,
as used in the initial case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
Lemma 7.2.2(2), p. 123 and §7.3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
