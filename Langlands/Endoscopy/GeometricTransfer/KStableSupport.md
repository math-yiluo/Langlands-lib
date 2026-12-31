# Stable and geometric semisimple support in real K-spaces

The first paragraph of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.5.7 (p. 134), describes the real distribution space
for a stable semisimple class by its summands on the K-space components.
`KOrbital.geomOver` allows any set $O$ in the disjoint union. `atStableClass` takes
$O$ to be `stableSemisimpleClass K s` for a semisimple representative $s$. This set
consists of the semisimple $t$ satisfying `K.Stable s t`. After transporting
$s$ to the component of $t$ as in I.1.11, the conjugator must belong to
`K.Y s t.1`. Its Galois differences, corrected by the frame cocycle,
must lie in the product of the neutral centralizer with the fixed center
(I.4.4, (st1), and I.4.7, pp. 85–86).

The names `geometricSemisimpleClass` and `atGeometricClass` refer to
`KOrbital.stableClass` and `KOrbital.atClass` in [KSupport](KSupport.md).
Membership in `geometricSemisimpleClass K s` requires `K.Conjugate s t`
and semisimplicity of $t$. `stableSemisimpleClass_subset_geometric` uses `MW.kStable`
to deduce geometric conjugacy from (st1). The converse can fail for
singular semisimple points. `atGeometricClass` takes the entire geometric
class as support, as in the full-Levi component pairing. It contains
`atStableClass` by `atStableClass_le_atGeometricClass`. Indeed, `geomOver_mono`
retains each semisimple factor witnessing membership in the smaller
locus and uses monotonicity of distribution support.

`stableSemisimpleClass_eq` uses symmetry and transitivity of the stable relation
to change representatives. Thus in a component meeting the class,
`part_stableSemisimpleClass` changes to a representative there and applies the
same-component comparison in `MW.kStable` to obtain `MW.StableInChart`.
`stable_conj` proves that rational twisted conjugation preserves the
stable relation. In the reverse direction the conjugator is the constant
geometric point attached to the inverse rational element. Each Galois
difference is one, and symmetry gives the stated direction.
