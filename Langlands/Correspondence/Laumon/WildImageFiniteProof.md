# Wild inertia acts through a finite quotient on continuous ℓ-adic representations

`Langlands.Henniart.Laumon.wildImageFinite` proves
`Langlands.Henniart.Laumon.WildImageFiniteStatement` of `Langlands.Correspondence.Laumon.Slopes`,
at its universe parameters `u₁, u₂, u₃, u₄`. The statement concerns:

- a nonarchimedean local field `K` of either characteristic, with separable closure `Ω`;
- a prime `ℓ` with `((ℓ : ℕ) : 𝓀[K]) ≠ 0`;
- a topological group `H` with a homomorphism `f : H →* (Ω ≃ₐ[K] Ω)` that is a topological
  embedding and whose image contains wild inertia `P = localWildInertia K Ω`;
- a finite-dimensional representation `A` of `H` over `PadicAlgCl ℓ` that is continuous
  (`IsLadicContinuous`) and defined over a finite extension of `ℚ_[ℓ]`
  (`IsLadicDefinedOverFiniteExtension`).

Its conclusion has three clauses:

1. there is a finite Galois subextension `L` such that every `h` with `f h ∈ P` and trivial
   restriction to `L` acts trivially;
2. the image of `(localWildInertia K Ω).comap f` under `A.representation` is finite;
3. there is `u > 0` such that every `h` with `f h ∈ G^u = localAbsoluteUpperRamificationGroup K Ω u`
   acts trivially.

## Proof

Write `p = ringChar 𝓀[K]` and `E = PadicAlgCl ℓ`. The arithmetic facts are those of
`Langlands.Henniart.ladicFiniteInertia`:

- `p` is prime, being the characteristic of the finite field `𝓀[K]`;
- `ℓ` and `p` are coprime (`Nat.coprime_primes`), because `ℓ = p` would make `(ℓ : 𝓀[K]) = 0`;
- `(ℓ : E) ≠ 0`, and `‖(ℓ : E)‖ < 1` by `PadicAlgCl.norm_extends` and `Padic.norm_p_lt_one`.

**Neighbourhoods of `1` in `H`.** Let `U` be a neighbourhood of `1` in `H`. Since `f` is an
embedding, `U` contains the preimage under `f` of a neighbourhood of `1` in the Krull topology
(`IsInducing.nhds_eq_comap`). That neighbourhood contains the fixing subgroup of a finite
Galois subextension `L` (`InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois`), that is,
the automorphisms with trivial restriction to `L`
(`FiniteGaloisIntermediateField.mem_fixingSubgroup_iff`). So `U` contains every `h` with
`absoluteFiniteRestriction K Ω L (f h) = 1`. In particular `U` contains the kernel of the
composite `H → Gal(L/K)`, a normal subgroup of finite index.

**The ℓ-adic input.** By the previous paragraph, `H` satisfies the hypothesis of
`Langlands.LadicMonodromy.exists_mem_nhds_forall_eq_one_of_coprime_pow_mem` (from
`Langlands.Representation.LadicCoprimeKernel`). Continuity is `IsLadicContinuous ℓ A` itself.
The lemma gives a neighbourhood `U` of `1` in `H`. Every `h ∈ U` that has, in every
neighbourhood of `1`, a power `h ^ m` with `m` coprime to `ℓ` acts trivially. Choose `L` such
that `U` contains every `h` with trivial restriction of `f h` to `L`.

**Clause 1.** Let `f h ∈ P` with trivial restriction to `L`. Then `h ∈ U`. Let `W` be a
neighbourhood of `1` in `H`, and choose a finite Galois subextension `M` for `W` as above. By
`exists_pow_eq_one_of_mem_localWildInertia` (from
`Langlands.LocalFactor.Ramification.Herbrand.LocalWildRestriction`), the restriction of `f h`
to `M` has order dividing `p ^ a` for some `a`. So `h ^ (p ^ a)` lies in `W`, and `p ^ a` is
coprime to `ℓ` (`Nat.Coprime.pow_right`). Hence `h` acts trivially.

**Clause 2.** Apply `Langlands.LadicMonodromy.image_finite_of_forall_eq_one` to the subgroup
`(localWildInertia K Ω).comap f` and the homomorphism `H → Gal(L/K)`, `h ↦` the restriction of
`f h` to `L`, whose target is finite. Clause 1 is its hypothesis.

**Clause 3.** By `exists_pos_forall_absoluteFiniteRestriction_eq_one` there is `u > 0` such that
every element of `G^u` restricts to `1` on `L`. By
`localAbsoluteUpperRamificationGroup_le_localWildInertia`, `G^u` lies in `P`. So clause 1 applies
to every `h` with `f h ∈ G^u`.

The hypotheses `localWildInertia K Ω ≤ f.range` and `IsLadicDefinedOverFiniteExtension ℓ A` are
not used. The argument needs neither a stable lattice nor the compactness of `P`: it uses only
the continuity of the action, and the fact that elements of `P` have `p`-power order at every
finite level.

## Sources

Laumon, Lemme (2.1.2.2), p. 152: on a `P`-module, `P` acts through a finite quotient, and
`I^λ` acts trivially for large `λ`. For the first assertion Laumon cites Serre–Tate 1968,
p. 515, noting that `P` is pro-`p` while the representation is ℓ-adic with `ℓ ≠ p`. For the
second he cites Serre, *Local Fields*, IV §3. The implemented route is described in
`Langlands/Representation/LadicCoprimeKernel.md` and
`Langlands/LocalFactor/Ramification/Herbrand/LocalWildRestriction.md`.

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), `laumon-1987-fourier-weil`, Lemme (2.1.2.2), p. 152.
  Retained PDF SHA-256 `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
- J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, GTM 67, Springer (1979),
  `serre-1979-local-fields`, IV §2, Corollary 3 to Proposition 7, p. 67, and IV §3,
  Proposition 14, p. 74. Retained PDF SHA-256
  `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.
