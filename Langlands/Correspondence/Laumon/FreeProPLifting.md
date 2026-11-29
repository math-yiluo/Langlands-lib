# A lifting criterion for free pro-`p` groups

Module `Langlands.Correspondence.Laumon.FreeProPLifting` (namespace
`Langlands.Henniart.Laumon`). It proves that a pro-`p` group is free pro-`p`, in the sense of
`IsFreeProPGroup` from `Langlands.Correspondence.Laumon.ProPCoverComparison`, when homomorphisms
lift through central extensions by `ℤ/p`. This is criterion (3) of Katz, *Local-to-global
extensions of representations of fundamental groups* (Ann. Inst. Fourier 36 (1986)), (2.3.5),
p. 96 (after Shatz, *Profinite groups, arithmetic, and geometry*, Chapter III, Theorem 15).
Combined with the lifting theorem `Langlands.Continuous.exists_lift_of_subsingleton_two` it gives
Katz (2.3.8.1), p. 96: the maximal pro-`p` quotient of a compact group `G` with
`H²(G, 𝔽_p) = 0` is free pro-`p`.

Throughout, `p` is a prime (`Fact p.Prime`).

## Locally constant characters

`locConstChars p P` is the `ZMod p`-submodule of `P → ZMod p` consisting of the functions `f`
with `f (g * h) = f g + f h` that are locally constant. For a topological group these are the
continuous additive characters `P → 𝔽_p` (with `𝔽_p` discrete); local constancy is used
because it is stable under sums without any topology on `ZMod p`.

- `map_one_of_mem_locConstChars`, `map_pow_of_mem_locConstChars`: such `f` satisfies `f 1 = 0`
  and `f (g ^ n) = n • f g`.
- `toAdd_mem_locConstChars`: a homomorphism `χ : P →* Multiplicative (ZMod p)` with open kernel
  gives the element `toAdd ∘ χ` (it is locally constant by
  `Langlands.ProP.isLocallyConstant_of_isOpen_ker`).

## A family dual to a basis

Let `b` be a basis of `locConstChars p P` indexed by `I`.

`apply_eq_repr_of_dual`: if `x : I → P` satisfies `b i (x j) = if i = j then 1 else 0`, then
`v (x j) = b.repr v j` for every `v`. Both sides are linear in `v` and agree on the basis
(`Module.Basis.ext`).

`basisCharMap b : P →* (I → Multiplicative (ZMod p))` sends `g` to `(ofAdd (b i g))ᵢ`; it is
continuous (`continuous_basisCharMap`) because each coordinate is locally constant.

`basisCharMap_surjective`: for compact `P` the map is surjective. Proof. Fix a target `t`. For a
finite set `J ⊆ I`, the image of `g ↦ (b j g)_{j ∈ J}` is a subspace `W` of `𝔽_p^J` (closed under
scalars because `a • w` is the image of `g ^ a.val`). If `W ≠ ⊤`, a nonzero linear form `f`
vanishes on `W` (`Submodule.exists_le_ker_of_lt_top`); with `a_j = f(e_j)` the character
`∑_{j ∈ J} a_j • b j` vanishes at every `g`, so all `a_j = 0` by linear independence and `f = 0`,
a contradiction. Hence the closed sets `C_J = {g | basisCharMap b g j = t j for j ∈ J}` are
nonempty; they form a directed family (`C_{J ∪ J'} ⊆ C_J ∩ C_{J'}`), so by compactness their
intersection is nonempty
(`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`), and any of its points
maps to `t`.

`exists_dual_family`: if `P` is moreover zero-dimensional, there is `x : I → P` with
`b i (x j) = if i = j then 1 else 0` and `x` tending to `1` along the cofinite filter. The family
of "unit vectors" `z j` of `∏_I 𝔽_p` tends to `1` in the product topology (each coordinate is
eventually `1`), and `Langlands.ProP.exists_lift_tendsto_one` lifts it along the continuous
surjection `basisCharMap b` to a family tending to `1`.

## The criterion

`HasCentralLifts p P`: for all finite `p`-groups `E`, groups `A` (in the universe of `P`),
surjections `β : E →* A` and injections `ι : Multiplicative (ZMod p) →* E` with central image
equal to `β.ker`, every homomorphism `ψ : P →* A` with open kernel is `β ∘ ψ'` for some
`ψ' : P →* E` with open kernel.

`exists_hom_of_hasCentralLifts`: assume `HasCentralLifts p P`, and let `x` be dual to `b` with
`{i | x i ∉ U}` finite for each open normal `U`. Then for every finite `p`-group `H` and family
`h : I → H` with finitely many `h i ≠ 1`, some homomorphism `φ : P →* H` with open kernel has
`φ (x i) = h i` for all `i`. Proof by strong induction on the order of `H`. A trivial `H` takes
`φ = 1`. Otherwise the center of `H` is nontrivial (`IsPGroup.center_nontrivial`) and contains an
element `z` of order `p` (Cauchy, `exists_prime_orderOf_dvd_card'`); `Z = ⟨z⟩` is central of
order `p`, so `ι : ℤ/p ≅ Z ⊆ H` (`mulEquivOfPrimeCardEq`) presents `H` as a central extension of
`H ⧸ Z`. By induction some `φ'` with open kernel sends `x i` to the class of `h i`, and the
hypothesis lifts it to `ψ : P →* H` with open kernel. For each `i` the element
`(ψ (x i))⁻¹ * h i` lies in `Z`, equal to `ι (ofAdd (c i))`; `c i = 0` unless `h i ≠ 1` or
`x i ∉ ψ.ker`, so `c` is finitely supported. The character `λ = b.repr.symm c` satisfies
`λ (x i) = c i`, and `φ g = ψ g * ι (ofAdd (λ g))` is a homomorphism because `ι` is central. It is
locally constant, so its kernel is open, and `φ (x i) = h i`.

`hom_eq_of_dual`: in a compact zero-dimensional group whose open normal quotients are
`p`-groups, two homomorphisms `φ₁ φ₂` with open kernels that agree on a family `x` dual to `b`
are equal. Proof. Their equalizer `S` contains `φ₁.ker ⊓ φ₂.ker`, so it is open, hence closed.
If `S ≠ ⊤`, `Langlands.ProP.exists_ne_one_le_ker` gives `χ ≠ 1` with open kernel containing `S`;
then `toAdd ∘ χ` is a locally constant character vanishing at all `x j`, so all its coordinates
in `b` vanish by `apply_eq_repr_of_dual`, so `χ = 1`, a contradiction.

`isFreeProPGroup_of_hasCentralLifts` (**the lifting criterion**): a pro-`p` group `P`
(`IsProPGroup p P`) with `HasCentralLifts p P` is a free pro-`p` group. Take
`b = Module.Basis.ofVectorSpace` (indexed by a type in the universe of `P`) and `x` from
`exists_dual_family`; `x` tends to `1`, so each open normal subgroup misses only finitely many
`x i`, and the two previous statements give existence and uniqueness. Compactness, the
Hausdorff property and total disconnectedness of `P` give the zero-dimensionality used above.

## The maximal pro-`p` quotient

`isFreeProPGroup_maximalProPQuotient`: let `G` be a compact topological group in universe `u`
whose continuous cohomology `continuousCohomology 2` of the trivial representation on
`ULift (ZMod p)` vanishes. Then `maximalProPQuotient p G` is a free pro-`p` group.

Proof. It is pro-`p` (`isProPGroup_maximalProPQuotient`). For central lifts, let `ψ` have open
kernel on `G(p)`; then `ψ ∘ (G → G(p))` has open kernel on `G`, and
`Langlands.Continuous.exists_lift_of_subsingleton_two` (with coefficients `ULift (ZMod p)`,
identified with `ℤ/p` through `AddEquiv.ulift`) lifts it to `ψ₀ : G →* E` with open kernel.
Since `E` is a `p`-group, `ψ₀` kills the maximal pro-`p` kernel (`maximalProPKernel_le_ker`) and
descends to `ψ' : G(p) →* E`; its kernel is open because its preimage in `G` is `ψ₀.ker` and
`G → G(p)` is a quotient map, and `β ∘ ψ' = ψ`.
