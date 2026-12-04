# Unitary local supercuspidal supports

```lean
Langlands.Automorphic.IsobaricData.IsUnitarySupport.{uK, uV}
  {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)
  (s : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat)) : Prop
```

The module `Langlands.Automorphic.IsobaricUnitarySupport` contains one
definition and no theorem.

## The definition

A local supercuspidal support, as attached to isobaric data by
`IsobaricData.HasLocalSupercuspidalSupport`, is a multiset `s` of
successor-rank labels `⟨r, π⟩`, where `π` is a genuine supercuspidal class of
`GL_{r+1}(K)`. `IsUnitarySupport K s` says

```lean
∃ a : VirtualRepresentation.PadicSupercuspidal.UnitaryLattice.{uK, uV} K,
  localSupportLattice K s = VirtualRepresentation.PadicSupercuspidal.includeUnitary K a
```

Here `localSupportLattice K s` (module
`Langlands.Automorphic.IsobaricSupportLattice`) is the sum, over all occurrences
of `s` counted with multiplicity, of the basis elements of the free integral
supercuspidal lattice `PadicSupercuspidal.Lattice K`.
`PadicSupercuspidal.UnitaryLattice K` is the free integral lattice on the
unitary basis, the supercuspidal classes that are unitarizable
(`GeneralLinear.SupercuspidalClass.IsUnitarizable`: they carry an invariant
positive definite Hermitian form). `PadicSupercuspidal.includeUnitary K`
(module `Langlands.VirtualRepresentation.Supercuspidal.Basic`) includes it in
the full lattice by extending coefficients by zero.

## Meaning

The coefficient of the lattice element of `s` at a class is the number of
occurrences of that class in `s`, and the image of `includeUnitary` consists
of the elements whose coefficients vanish off the unitary classes. So
`IsUnitarySupport K s` says that every class occurring in `s` is unitarizable.
This equivalence is an explanation; this file does not prove it. The lattice
form is the one in which `exists_witnessedGenerators_cyclicComparisonTC`
(module `Langlands.Global.Arithmetic.HenniartWitnessedCyclicComparisonTC`)
holds the local supports of both data where it applies clause N′ of
`Unramified.CyclicStrongBaseChangeSupportStatement`: there the lattice
elements of the two supports are given as values of `includeUnitary`.

The unitary map used is the one of the supercuspidal lattice,
`VirtualRepresentation.PadicSupercuspidal.includeUnitary`, whose target is the
lattice of `localSupportLattice`. The Weil-group lattice of
`Langlands.VirtualRepresentation.Weil.Local` has its own `includeUnitary`,
which is not the one used here.

## Universes

`uK` is the universe of the p-adic field `K` and `uV` that of the genuine
supercuspidal classes, as in `localSupportLattice`.
