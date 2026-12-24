# Hilbert's Theorem 90 for a torus over small open subgroups, proof

The module `Langlands.GroupScheme.Rational.TorusGaloisHilbert90Proof` proves

`Langlands.GroupScheme.torusGaloisHilbert90 : TorusGaloisHilbert90Statement`.

## Helper lemma

`Langlands.GroupScheme.TorusGaloisHilbert90.exists_split_intermediate`: a
torus `T` over `F` splits over some intermediate field `E` of `K/F` that is
finite-dimensional over `F`. `torusFiniteGaloisSplitting` gives a finite
Galois extension `L` of `F` splitting `T`; `L` embeds in the separably closed
field `K` (`IsSepClosed.lift`), and `E` is the normal closure of the image,
over which `T` is split by `IsSplitTorus.baseChange_fieldTower`.

## Proof of `torusGaloisHilbert90`

Take `Δ₀ = Gal(K/E)`, the fixing subgroup of `E`, which is open. Let `Δ ≤ Δ₀`
be open and `L'` its fixed field. By infinite Galois theory `Gal(K/L') = Δ`
and `L'` is finite over `F`; `E ≤ L'`, so `T` is split over `L'`.

The Library's `coefficientBaseChangeEquiv F L' K T` identifies `K`-points of
`T_{L'}` (as an `L'`-group) with `K`-points of `T`, compatibly with the Galois
actions of `Gal(K/L')` and its image in `Gal(K/F)`
(`coefficientBaseChangeEquiv_conjugate`). Transported along it, `a` restricted
to `Gal(K/L')` is a cocycle `d` with values in the `K`-points of the split
torus `T_{L'}`. Since `a` is locally constant and `a(1) = 1`, `d` is trivial on
the fixing subgroup of a finite extension `M` of `L'`
(`krullTopology_mem_nhds_one_iff` and `TorusH1.restrict_finite`), and
`TorusH1.split_coboundary_of_finite` (Hilbert 90 for split tori, in
`Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof`) makes `d` a
coboundary `d(τ) = b⁻¹ τ(b)`. Transporting `b` back gives `t`, and each
`δ ∈ Δ` is the image of an element of `Gal(K/L')`
(`IntermediateField.fixingSubgroupEquiv`).

This is Serre, *Galois cohomology*, Springer 1997, III §4.3, step (ii) of the
proof of Theorem 4 (printed p. 145): over a finite splitting field the torus
is a product of copies of `G_m`, whose `H¹` vanishes by Hilbert's Theorem 90.
