# The local cyclic step at a place with a single place above it

Module `Langlands.Automorphic.Unramified.UniquePlaceLocalStep`.

Let `E/F` be a Galois extension of number fields, both in one universe `u`, let `v` be a finite
place of `F`, and let `w` be the only place of `E` above `v`. The completion `E_w/F_v` is a
Galois extension of degree `[E : F]`. When `[E : F]` is prime, the module packages the extension
of completions as a cyclic prime-degree step of `p`-adic fields
(`Henniart.Numerical.CyclicPrimeStep`) whose base and top are the completions themselves.

## Declarations

The declarations are in `Langlands.Automorphic.Unramified`.

- `completionPadicAlgHomAt v w hpF hpE`: the completion map `F_v → E_w`
  (`FiniteExtension.completionMap`) as a homomorphism of `ℚ_p`-algebras, for the packages
  `CompletionPadic.padicFieldAt v hpF` and `padicFieldAt w hpE` over a prime `p` equal to the
  residue characteristic. Compatibility with the `ℚ_p`-structures is
  `CompletionPadic.completionMap_comp_padicMap`.
  [Canonical p-adic completions in number-field towers](../../Global/CompletionPadicTower.md)
- `uniquePlaceStep hprime v w hw hpF hpE`: for `E/F` Galois with `[E : F]` prime, the step with
  base `padicFieldAt v hpF`, top `padicFieldAt w hpE` and embedding `completionPadicAlgHomAt`.
  The step is Galois by `isGalois_adicCompletion`. Its Galois group has order `[E_w : F_v]`
  by `IsGalois.card_aut_eq_finrank` and `FiniteExtension.local_finite`. The degree is `[E : F]`
  by `localDegree_eq_global_of_unique`.
  [Galois comparison at a unique finite place](../../Global/AdelicFunctoriality/UniquePlaceCompletion.md)
- `uniquePlaceStep_base`, `uniquePlaceStep_top`, `uniquePlaceStep_embedding_apply`: the base,
  top and embedding are as stated, by definition.
- `uniquePlaceStep_degree`: the degree of the step is `[E : F]` by
  `localDegree_eq_global_of_unique`.

Because base and top are the completions themselves, the identifications with the completions
required by clause N′ of `CyclicStrongBaseChangeSupportStatement` can be taken to be the
identities, and in a tower of such steps the top of one step is, by definition, the base of the
next.

## Source

J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67 (1979), Chapter II, §3,
Theorem 1 and Corollary 4 (printed pp. 30–31, PDF pp. 38–39) give the completion degree
formula and the Galois property of the completion. Source ID `serre-1979-local-fields`,
SHA-256 `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`. The degree
equality specializes the sum of ramification indices times residue degrees to the single
place `w`. [Local degrees](../../Global/AdelicFunctoriality/LocalDegree.md)
