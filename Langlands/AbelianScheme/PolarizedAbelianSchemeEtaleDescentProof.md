# Effective étale descent of a polarized abelian scheme: proof

`polarizedAbelianSchemeEtaleDescent` proves `PolarizedAbelianSchemeEtaleDescentStatement`:
over a locally noetherian base `B`, a polarized abelian scheme `A` over `U` with a
polarization-preserving Čech datum `D` along a surjective étale `p : U ⟶ B` descends to a
polarized abelian scheme over `B`.

The proof assembles four constructions.

1. **The group scheme.** `PolarizedEtaleDescent.groupSolution D hlam hcompat` (module
   `PolarizedEtaleDescent.GroupSolution`) is a solution `s` of the datum `D`: a group scheme
   `s.obj` over `B`, an isomorphism `s.iso` of its base change along `p` with the group
   scheme of `A`, and the compatibility `s.compatible` of `s.iso` with the canonical datum of
   `s.obj` and `D`. It comes from the equivariant structure on the diagonal Poincaré bundle
   `(1, λ)^*𝒫` given by the polarization (`PolarizedEtaleDescent.equivariantBundle`); this
   bundle is ample after affine base change, so descent of schemes with an ample equivariant
   line bundle applies (`Datum.ampleSolution`).
2. **The abelian scheme.** `A₀ = ofEtaleBaseChange p s.obj s.iso` (module
   `AbelianOfEtaleBaseChange`) is `s.obj` as an abelian scheme: commutativity, smoothness,
   properness and geometric connectedness descend from `A` along `p`. The isomorphism
   `e = ofEtaleBaseChangeIso p s.obj s.iso : (baseChange p).obj A₀ ≅ A` has underlying group
   homomorphism `s.iso.hom`, so `s.compatible` is the required compatibility of
   `canonicalDatum p A₀.toGrp` with `D` along `groupHom e.hom`.
3. **The dual witness.** `B` is locally noetherian, hence quasi-separated, so
   `V = DualWitness.ofQuasiSeparated A₀` is a dual witness for `A₀`.
4. **The polarization.** `λ₀ = descendedMap e V he hcompat` (module
   `PolarizedEtaleDescent.PolarizationDescent`) is the descent along `p` of the transport of
   `lam` along `e`. `isPolarization_descendedMap` shows that it is a polarization, and
   `pullbackMap_descendedMap` is the final equation
   `DualWitness.transportMap P e (V.pullback P p) W lam =
   V.pullbackMap P p (V.pullback P p) λ₀` of the statement.

The witnesses of the existential are `A₀`, `V`, `λ₀` and `e`, with the three properties
above.
