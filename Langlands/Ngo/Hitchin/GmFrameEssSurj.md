# Every multiplicative torsor is a frame torsor

This module proves that the frame functor `frameFunctor Y` of
`GmFrameTorsor` is essentially surjective (`essSurj`): every fppf
$\mathbb G_m$-torsor $P$ on $Y$ is isomorphic to the frame torsor of a line
bundle. The line bundle is obtained by descending the trivial line on $P$ along
the structure map $\pi : P \to Y$, with gluing twisted by the torsor
structure. This is the usual construction of the line bundle associated with a
$\mathbb G_m$-torsor, here carried out by fpqc descent in the Picard groupoid.

## The twisted descent datum

For two points $f_1, f_2$ of $P$ over the same map $q : Y' \to Y$,
`diffUnit P q f₁ f₂` is the unit of $Y'$ carrying $f_2$ to $f_1$ (the
torsor difference `torsorDiff` read through `Gm.pointsEquiv`). It is trivial
on equal points (`diffUnit_self`), multiplicative (`diffUnit_mul`), compatible
with restriction (`diffUnit_naturality`), and the difference of $g \cdot x$
and $x$ is the unit of $g$ (`diffUnit_smul`).

`trivOver P` is $\pi^*\mathcal O_Y$, and `unitAut P f r` is the scalar
automorphism of its pullback along $f$ given by a unit $r$; it commutes with
all arrows (`unitAut_comm`, from `unitHomEquiv_comm`) and is multiplicative and
compatible with restriction (`unitAut_one`, `unitAut_mul`,
`unitAut_pullHom`). The family `twist P q f₁ f₂` is `unitAut` of
`diffUnit P q f₁ f₂`; `twist_pullHom`, `twist_self` and `twist_comp` are the
hypotheses of `twistedDescentData` (module `GmFrameEquivalence`), and
`descentData P` is the resulting descent datum on $\pi^*\mathcal O_Y$ along
$\pi$.

## Descent and the frame

Since $\pi$ is flat, surjective and locally of finite presentation, the descent
functor of the Picard pseudofunctor along $\pi$ is an equivalence
(`isEquivalence_toDescentData` with `ofArrows_mem_fpqc`). `descendedLine P` is
a line bundle on $Y$ whose descent datum is isomorphic to `descentData P`
(`descendedIso P`), and `descendedFrame P` is the resulting isomorphism
$\pi^*\mathcal O_Y \simeq \pi^*(\text{descendedLine } P)$.

`descendedFrame_smul` shows that the restriction of this frame along $g \cdot x$
is `scalar Z g` composed with its restriction along $x$; it follows from
`twisted_pullHom_eq` and `diffUnit_smul`. Hence the map
`toFrames P : P → frameTorsor (descendedLine P)` corresponding under
`frameEquiv` to `descendedFrame P` is equivariant (`toFrames_equivariant`).
`toFramesHom P` is this map as an arrow of torsors (an isomorphism, torsors
forming a groupoid), and it exhibits $P$ in the essential image.
