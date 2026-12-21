# Restriction of local Hecke bounds

Let $u:H\to G$ be a closed embedding and open group homomorphism, and let
$j:G\to M$ map into the group of an irreducible norm-preserving action.
Assume `IsCentralizerFactor` for both maps. The group $G$ has an admissible
model $\tau$ with a nonzero map into the action via $j$.

`HasModelMap.small_restrict` gives the small compression bound for $j\circ u$
when $G$ has compact open subgroups inside every identity neighborhood.
Admissibility pulls back along the continuous open homomorphism. Smoothness
uses preimages of open subgroups, and fixed spaces are those for the open
images. Taking the preimage of a compact open subgroup inside $u(U)$ gives
a compact open subgroup inside $U$. The result follows from
`HasModelMap.small` and `IsCentralizerFactor.comp`.

For a compact open subgroup $K$ of $G$, `HasLevelCorrection` means that every
$k\in K$ can be written as $z u(h)$ with $z\in K$ commuting with $u(H)$.
In particular $u(h)\in K$. This condition captures the scalar corrections
used to pass from a full block to its determinant-power subgroup.

`centralizerFixedModel` restricts $\tau$ to $H$ on the vectors fixed by
$K\cap Z_G(u(H))$. This is an admissible subrepresentation of the pullback.
Its vectors fixed by $u^{-1}(K)$ are fixed by all of $K$ by the correction
property. Thus their dimension is bounded by that of $\tau^K$.
If the ambient action has a nonzero $K$-fixed vector, `HasModelMap.exists_fixed`
gives an intertwiner nonzero on some vector in $\tau^K$. This supplies a
nonzero map for the smaller model. `HasModelMap.scalar_restrict` then applies
`HasModelMap.scalar` when $\dim \tau^K\le 1$. The bound is needed only on
the smaller model and makes no assertion about the dimension of the whole
ambient fixed space.
