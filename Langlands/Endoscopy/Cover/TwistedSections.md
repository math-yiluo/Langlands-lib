# Relative position of the two covered torus embeddings

`coveredSection f` is the matrix part of the image under `f` of the point
with dual coordinate $1$ above $w$. This section need not be a homomorphism.

`TwistedSectionsStatement` concerns a common torus in $G$ and $H$ with
a common dual embedding $j$ into the ambient matrix group. Assume that the
signed roots of $G$ split into those of $H$ (with their given labels) and a
complement $Q$, with the gauge of $G$ restricted to both pieces. The statement
uses `RootParameterStatement`, the two `ChiComparisonLaw` hypotheses, the
parameter formulas for $H$ and $Q$, and continuous compatible χ-data in the
indicated classical and cover conventions. The classical input is an ordinary
continuous cocycle $a$ satisfying `IsDeltaIIITwoCocycle` after passing to
character coordinates. In particular this comparison uses the matrix group
of the endoscopic datum itself for the $H$ side.

Write $g,h$ for the two covered sections. The Tits cocycle of $Q$ is the
quotient of the two Tits cocycles. The pointwise relative position
$k(w)=j^{-1}(h(w)g(w)^{-1})$ lies over the actual matrix quotient,
so $h(w)=j(k(w))g(w)$. It gives a unique continuous `ParameterCochain` $c$
for $Q$. For **each** Weil choice on $Q$ the associated χ-parameter $r$
satisfies $c=r z$ for an ordinary cocycle $z$ cohomologous to $a$.
Consequently any map satisfying `IsOrdinaryTorusLLC` takes $z$ and $a$ to
the same character.

The χ-parameters come from Kaletha, *On L-embeddings and
double covers of tori over local fields*, §3.4. The calculation specializes
the comparison in *Covers of reductive groups and functoriality*,
arXiv:2209.14357v2, §§4.3–4.5, pp. 63 and 66–68.
Specifically, the two twisted sections differ by $j(a)$, so removing their
χ-parameters gives $(r_G/r_H)a$ as in the proof of Proposition 4.5.1 on
p. 67. Different Weil choices account for the principal cocycle. This step
precedes the further correction for a z-pair.
