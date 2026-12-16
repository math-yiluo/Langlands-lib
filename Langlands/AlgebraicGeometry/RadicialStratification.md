# Stratification by finite radicial inverse images

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), p. 94, §5.3, obtains (5.3.3) from the map of the pointed space of
simultaneous normalizations to the pointed parameter space after extending
the ground field. The scheme argument is isolated here for a general
finite type morphism $f:X\to Y$ with $Y$ Noetherian.

In `Langlands.AlgebraicGeometry`, `BijectiveOnGeometricPoints f` means
that for each algebraically closed field $K$, postcomposition gives a
bijection $X(K)\to Y(K)$. The points here are morphisms of schemes from
$\operatorname{Spec} K$. In the relative situation such a morphism also
determines its map to the base.

`RadicialStratificationStatement` asserts that under this hypothesis $f$
is surjective, universally injective and locally quasi-finite, and admits
a `RadicialStratification f`. Quasi-compactness is included in finite type.
The structure consists of the following data.

* `strata` is a `Langlands.Topology.FrontierStratification` of $|Y|$.
  The finite set of labels is ordered so that the closure of a stratum
  is the union of the strata with smaller or equal label.
* For each label $i$ there is an integral scheme $Y_i$ with an immersion
  into $Y$ whose image is that stratum. This gives the stratum its reduced
  locally closed scheme structure.
* For each $i$ the projection $X\times_Y Y_i\to Y_i$ is finite,
  surjective and radicial. The fibre product retains its scheme structure,
  including any nilpotents.

The local step behind the formulation is to restrict to an irreducible
closed subset with its reduced structure and shrink to a nonempty open
where the morphism is finite. There is just one point over its generic
point. After choosing an affine neighbourhood of this point, one can shrink
the base to avoid the constructible image of the complement and then clear
denominators in the integral equations of the generic fibre. Finiteness
persists on further open pieces, the condition used by the Noetherian
refinement in `Langlands.Topology.FrontierStratification`.
