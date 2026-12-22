# Positive-weight bracket surjectivity from an invariant pairing

The module `Langlands.Endoscopy.Weighted.AmbientBracketDuality` proves that
`InvariantWeightPairingStatement` (module `Langlands.Endoscopy.Weighted.InvariantWeightPairing`)
implies `AmbientBracketSurjectivityStatement` (module
`Langlands.Endoscopy.Weighted.AmbientBracketSurjectivity`). Combined with
`invariantWeightPairing`, which proves the pairing statement, it proves the surjectivity
statement as `ambientBracketSurjectivity`. The implication is the duality argument of
Jantzen, *Nilpotent orbits in representation theory* (source
`jantzen-2004-nilpotent-orbits-lie-theory`), Lemma 5.7, printed pp. 52–53, in the direction
"`𝔤_X ∩ 𝔤(-k) = 0` implies `[𝔤(k - 2), X] = 𝔤(k)`", for `k ≥ 3`, arranged so that it uses
only a form pairing nonzero opposite weights.

## Contents

* `exists_lie_eq_of_skew_pairing` (linear algebra over a field `K`, for a Lie algebra `L` and
  a bilinear form `B` with `B ⁅X, a⁆ b = -B a ⁅X, b⁆`). Let `P, Q, R, S` be subspaces with `Q`
  and `R` finite-dimensional, `ad X (P) ⊆ Q` and `ad X (R) ⊆ S`. Suppose that a `y ∈ Q` with
  `B y R = 0` is zero, that a `c ∈ S` with `B P c = 0` is zero, and that `ad X` is injective on
  `R`. Then `ad X` maps `P` onto `Q`.

  Proof: put `W = ad X (P) ⊆ Q`. The map `Q → R^*`, `y ↦ B y ·`, is injective, so
  `dim Q ≤ dim R`. The map `R → W^*`, `b ↦ B · b`, is injective: if `B W b = 0` then
  `B a ⁅X, b⁆ = -B ⁅X, a⁆ b = 0` for all `a ∈ P`, so `⁅X, b⁆ = 0` by the condition on `S`, and
  `b = 0` by injectivity on `R`. Hence `dim R ≤ dim W`, so `dim Q ≤ dim W` and `W = Q`.

* `bracket_surjective_of_skew_pairing`. For a group scheme `G` over a field `k` (affine and
  locally of finite type), a cocharacter `ν`, and a symmetric form `B` on `Lie(G)(k)` that is
  skew for `ad X` and pairs each weight space `𝔤(w)`, `w ≠ 0`, injectively against `𝔤(-w)`:
  if `X ∈ 𝔤(2)` and no nonzero vector of negative weight commutes with `X`, then every
  `y ∈ 𝔤(i + 2)` with `i ≥ 1` equals `⁅z, X⁆` for some `z`. It applies the previous lemma
  with `P = 𝔤(i)`, `Q = 𝔤(i + 2)`, `R = 𝔤(-(i + 2))` and `S = 𝔤(-i)`, all of nonzero weight;
  `ad X` raises weights by `2` (`Lie.lie_mem_weightSpace_add`), the condition on `S` follows
  from the pairing of `𝔤(-i)` against `𝔤(i)` and the symmetry of `B`, and injectivity on `R`
  is the centralizer hypothesis at the weight `-(i + 2)`. The lemma gives `z ∈ 𝔤(i)` with
  `⁅X, z⁆ = -y`, so `⁅z, X⁆ = y`. Finite-dimensionality of `Lie(G)(k)` is
  `Lie.finiteDimensional_lieKernel`.

* `ambientBracketSurjectivity_of_invariantWeightPairing :
  InvariantWeightPairingStatement → AmbientBracketSurjectivityStatement`. Given the hypotheses
  of the surjectivity statement, a connected reductive group is smooth
  (`IsConnectedReductive.smooth`), hence locally of finite type, and the form supplied by the
  pairing statement satisfies the hypotheses of `bracket_surjective_of_skew_pairing`.

* `ambientBracketSurjectivity : AmbientBracketSurjectivityStatement` applies the previous
  theorem to `invariantWeightPairing` (module
  `Langlands.Endoscopy.Weighted.InvariantWeightPairingProof`), which proves the pairing
  statement with the Killing form.
