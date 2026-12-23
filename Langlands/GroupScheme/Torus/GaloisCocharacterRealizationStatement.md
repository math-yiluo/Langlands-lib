# Realizing a cocharacter lattice and a map

Let \(K\) be a separable closure of a field \(F\) and write
\(\Gamma=\operatorname{Gal}(K/F)\), with its Krull topology.
Let \(M\) be a finite free integral module with a \(\Gamma\)-action whose
kernel is open. Given an \(F\)-torus \(T\) and an equivariant additive map
\(y:M\to X_*(T_K)\), `TorusGaloisCocharacterRealizationStatement` asserts
the existence of an \(F\)-torus \(S\), a homomorphism \(f:S\to T\) over
\(F\), and a \(\Gamma\)-equivariant additive isomorphism
\(e:M\simeq X_*(S_K)\) such that
\[
f_K\circ e(m)=y(m)\qquad(m\in M).
\]
Here \(F,K,M\) lie in one universe. Cocharacters are actual morphisms from
the multiplicative group over \(K\). The statement allows arbitrary \(y\),
including maps with a kernel.

## Origin

This is the covariant form of Galois lattice realization together with
descent of a morphism. At a finite Galois level splitting \(T\) and
trivializing the action on \(M\), the character lattice to realize is
\(M^\vee\), and the map on characters is the transpose of \(y\) under
the perfect lattice pairing. These are the inputs of
`torusGaloisLatticeRealization` and
`IsSplitTorus.existsUnique_hom_of_equivariant_characterMap`.
The formulation over \(K\) uses the comparison of split cocharacters
under extension of scalars expressed by `cocharacterLattice.towerExtension_bijective`
and `cocharacterLattice.towerExtension_galois`. This file states the
result. It is useful, for example, for mapping a torus attached to a
signed permutation lattice into a torus with a prescribed family of
cocharacters.
