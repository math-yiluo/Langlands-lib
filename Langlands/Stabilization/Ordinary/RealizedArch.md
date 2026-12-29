# The archimedean compact subgroup from transfer levels

`RealizedTests.archCompact Lv Z hV` supplies the compact subgroup used by
`GeometricTests.hecke`. Here `Lv` gives the transfer levels of a global
K-group, `Z` is its central torus, and `hV` says that the finite set of places
\(V\) contains every infinite place. On a tuple \(j\) of local component
labels the subgroup is
\[
  \prod_{v\in V} K^0_{v,j_v}, \qquad
  K^0_{v,j_v} =
  \begin{cases}
    \mathrm{Lv}.K(v,j_v) & v\text{ infinite},\\
    \{1\} & v\text{ finite}.
  \end{cases}
\]
This construction derives the geometric compact subgroup directly from
`TransferLevels.compact` and `TransferLevels.maximal`. It retains the joint
archimedean test space.

To see that the product lies in the height domain, choose a global component
above \(j\) using `GlobalKGroup.onto`. The formula
`GlobalCentralTorus.domain_indices_explicit` applies because \(V\) contains
the infinite places. Transport each factor to the points over the completion.
Its image is compact by continuity of `ComponentLocalization.toPlacePoints`.
The lemma `GlobalKGroup.localHeight_compact` in `LeviLocalIwasawa` shows
that its local height is one. Transport back with `fromPlacePoints` and
multiply over \(V\). The resulting height is one, hence belongs to the
central height image.

The product is compact in the domain because the inclusion of the domain
into the point space is an embedding and the image is the full compact
product. For maximality, let a compact subgroup supported at infinity
contain this product. Its projection at each infinite place contains the
entire local factor, since every element of that factor extends by identities
elsewhere. The projection is compact and the factor is maximal compact, so
they coincide. At a finite place the projection is trivial by hypothesis.
This gives the reverse inclusion.

`archCompact_compatible` verifies `LocalLabels.ArchCompatible` by evaluation.
Conversely `LocalLabels.ArchCompatible.group_eq` identifies the group of
any compatible `GeometricTests.ArchCompact` on every component. The
compatibility condition and the trivial finite projections give containment
in the product, and the given maximality gives equality.

`heckeModel` builds `HeightRows.HeckeModel` from the levels, character,
`hV` and `SmoothStatement` for those data. The central inclusion follows
from `centralHeight` in `CentralHeightProof`. The proof `compactSupport` in
`RealizedCompactSupport` supplies compact support modulo the centre for
elementary tensors. This construction applies both to the original group
and to the auxiliary group with its own levels and character.
