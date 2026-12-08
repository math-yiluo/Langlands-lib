# Normalized infinite actions of Harris real factors

`normOneOfInfinite` sends an infinite adelic point to the slice \(|\nu|=1\)
in its real similitude coordinates. Every point of this slice has scale one,
so its inverse image under the infinite adelic chart maps back to that point.
For a division datum with connected reductive rational group, the canonical
infinite right action factors through this map. The two adelic points
involved have the same image in the canonical norm-one coordinates, and the
positive split centre acts trivially on the canonical automorphic quotient.

`normalizedInfiniteAction` pulls the norm-one action of a real Hilbert
representation back along `normOneOfInfinite`. When the real representation
has a central character, the scalar action of the positive split centre
makes norm-one irreducibility equivalent to real irreducibility. Surjectivity
then gives irreducibility for the normalized infinite action.

Under the Harris rank alternative \(3 \le n\) or a second real place,
`exists_normOneIsometry_of_infinitesimallyEquivalent` compares two real
representations unitary on the norm-one group with the same central
character. An infinitesimal equivalence gives a continuous Hilbert
intertwiner on the norm-one group by `harrisGKDetermination`. The inner
product pulled back by this intertwiner is invariant. Irreducibility shows
the pulled-back norm is a positive scalar multiple of the original norm.
Dividing the intertwiner by that scalar gives the linear isometric
equivalence.

These derived facts let the fixed-level finiteness argument compare
archimedean factors of the same infinitesimal type through the unitary
actions on the canonical quotient. The spectral isolation is in Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), proof of Lemma 4.2, p. 661.
