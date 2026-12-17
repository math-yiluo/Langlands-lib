# Vanishing of $H^2(\operatorname{Gal}(E/F), E^\times\otimes D)$ for lattices without invariants

The module `Langlands.GaloisCohomology.Local.EllipticTensorH2` proves two lemmas.

- `tateCohomology_zero_subsingleton`: for a finite group $G$ and an integral
  representation $D$ of $G$ with no nonzero invariant vector, the zeroth Tate
  cohomology $\widehat H^0(G,D)$ has at most one element. Every class there is
  the class of an invariant vector (`Langlands.Tate.zeroClass_surjective`), and
  the only invariant vector is $0$.
- `unitsTensor_h2_subsingleton`: let $E/F$ be a finite Galois extension of a
  nonarchimedean local field $F$ inside a separable closure $K$, with group
  $G=\operatorname{Gal}(E/F)$. Let $D$ be a representation of $G$ on a free
  module over the integers (`IntegralScalar`) with no nonzero invariant vector.
  Then the group cohomology $H^2(G,E^\times\otimes D)$ of the tensor product
  representation (`unitsRepresentation F E ⊗ D`) has at most one element.

## Mathematical content

This is the case of Tate–Nakayama duality needed for anisotropic tori: by
Tate's theorem, cup product with the fundamental class of local class field
theory is an isomorphism
$\widehat H^{q}(G,D)\to\widehat H^{q+2}(G,E^\times\otimes D)$ for every
$\mathbb Z$-free $G$-module $D$ (Serre, *Local Fields*, Ch. IX, §8, Theorem 14;
Milne, *Arithmetic Duality Theorems*, Ch. I, §2). For $q=0$ the source is
$D^G/N_G D=0$ when $D^G=0$.

## Proof

- `finiteInvariantStatement` (`Langlands.GaloisCohomology.Local.FiniteInvariantProof`)
  provides the fundamental class $a\in H^2(G,E^\times)$, and `localTateClass`
  (`Langlands.GaloisCohomology.Local.TateClassProof`) shows that $a$ satisfies
  Tate's conditions on all subgroups.
- `Langlands.Tate.freeTensorCup` (`Langlands.Cohomology.Tate.FreeTensorCupProof`)
  then makes left cup product with $a$ a bijection
  $\widehat H^0(G,D)\to\widehat H^{2+0}(G,E^\times\otimes D)$.
- The source has at most one element by `tateCohomology_zero_subsingleton`, so
  the target has at most one element; the isomorphism
  `TateCohomology.isoGroupCohomology 2` between Tate cohomology and group
  cohomology in degree $2$ transfers this to $H^2(G,E^\times\otimes D)$.
