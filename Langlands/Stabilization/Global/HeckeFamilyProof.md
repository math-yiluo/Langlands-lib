# Proof of the comparison on full families

`heckeFamily` proves [HeckeFamilyStatement](HeckeFamily.md). It passes from the grouped formula of Arthur §3.3, p. 143, (3.3.10), to arbitrary compatible representatives in §3.4, pp. 150–151.

`onLevel` takes a Hecke bound for the source and applies [level exhaustion](HeckeLevels.md) to find a level containing the initial excluded set. On that level admissibility makes the transferred orbital evaluations zero off the finite active set. Together with symmetric transfer this supplies both hypotheses of the [projection criterion](CompatibleFamily.md), which gives simultaneous matching and, at every coordinate satisfying the reverse image inclusion, surjectivity of the projection and `Embeds` for every spectral side identified with that projection.

For a given source and matching family, apply `ClassIdentity` at the chosen level. Compare its finite sum and the desired sum by extending both to the union of the active set and the support of the family. At an inactive index the representative and zero have the same stable orbital integrals. Stability and linearity force the class part there to vanish. Outside the support the representative is itself zero. In both cases grouping and multiplying by the coefficient preserve zero, so extending either sum leaves it unchanged.
