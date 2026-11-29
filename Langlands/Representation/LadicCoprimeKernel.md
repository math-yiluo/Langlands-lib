# Continuous ℓ-adic representations are trivial on prime-to-ℓ elements near `1`

The module `Langlands.Representation.LadicCoprimeKernel` proves two lemmas in the namespace
`Langlands.LadicMonodromy`. Neither refers to local fields. The application to wild inertia is
`Langlands.Henniart.Laumon.wildImageFinite` in
`Langlands.Correspondence.Laumon.WildImageFiniteProof`.

## `exists_mem_nhds_forall_eq_one_of_coprime_pow_mem`

The data and hypotheses are:

- a group `G` with a topology;
- a nontrivially normed field `E` with an ultrametric norm, a finite-dimensional `E`-vector
  space `V`, and a natural number `ℓ` with `(ℓ : E) ≠ 0` and `‖(ℓ : E)‖ < 1`;
- `hN`: every neighbourhood of `1` in `G` contains a normal subgroup of finite index;
- `ρ : G →* Module.End E V`, continuous for the module topology on `Module.End E V`.

The conclusion is that there is a neighbourhood `U` of `1` with the following property. Let
`g ∈ U` be such that every neighbourhood `W` of `1` contains a power `g ^ m` with `m` coprime
to `ℓ`. Then `ρ g = 1`.

Neither `ℓ` prime nor `E` algebraically closed is assumed.

### Proof

The proof uses the congruence subgroups of `Langlands.Representation.LadicMonodromy`. Fix the
basis `b = Module.finBasis E V` and put `λ = ‖(ℓ : E)‖`.

- `congruenceSet b ρ λ j` is the set of `g` such that every matrix entry of `ρ g - 1` has norm
  at most `λ ^ j`. By `congruenceSet_mem_nhds` it is a neighbourhood of `1`, since `ρ` is
  continuous and `λ > 0`.
- Under `hN` these sets are subgroups, `congruenceSubgroup b ρ _ _ hρ hN j`, written `H j`.
  They decrease in `j` (`congruenceSet_antitone`), and `g ∈ H j` with `j ≥ 1` implies
  `g ^ ℓ ∈ H (j + 1)` (`pow_mem_congruenceSet_succ`).

Take `U = H 2`. Let `g ∈ U` have the stated property, and fix `j`. Applied to the
neighbourhood `H j`, the property gives `m` coprime to `ℓ` with `g ^ m ∈ H j`. Then
`mem_of_coprime_pow_mem` gives `g ∈ H j`. So `g` lies in every `H j`: every entry of
`ρ g - 1` has norm at most `λ ^ j` for all `j`. Since `λ < 1`, `ρ g = 1` by
`eq_one_of_forall_mem_congruenceSet`.

## `image_finite_of_forall_eq_one`

Let `ρ : G →* M` be a monoid homomorphism, `φ : G →* Q` a homomorphism to a finite group, and
`P` a subgroup of `G`. Suppose `ρ g = 1` for every `g ∈ P` with `φ g = 1`. Then `ρ '' P` is
finite.

For each `q` in the image `φ(P)`, choose `g_q ∈ P` with `φ g_q = q`. For `g ∈ P` with
`φ g = q`, the element `g_q⁻¹ * g` lies in `P` and in the kernel of `φ`. So
`ρ (g_q⁻¹ * g) = 1` and `ρ g = ρ g_q`. Hence `ρ '' P` is contained in the range of the function
on `Q` that sends `q` to `ρ g_q` (and the other elements of `Q` to `1`). That range is finite
because `Q` is finite.

## Sources

The first lemma is the ℓ-adic step in the proof that wild inertia acts through a finite
quotient on an ℓ-adic representation when `ℓ ≠ p` (Laumon 1987, Lemme (2.1.2.2), p. 152).
Laumon proves that assertion by citing Serre–Tate 1968, p. 515, with the remark that wild
inertia is pro-`p` while the representation is ℓ-adic with `ℓ ≠ p`. The implemented route
works with entrywise congruences in the ultrametric norm of `E` and needs no stable lattice.

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), `laumon-1987-fourier-weil`, Lemme (2.1.2.2), p. 152.
  Retained PDF SHA-256 `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
- J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968),
  p. 515, as cited by Laumon. This file was not checked against that article.
