# The §4.4 normalization on an index-two extension and the split rank-one test

This file draws consequences of the sign normalization built into
[LocalIndexTwoAubert](LocalIndexTwoAubert.md). There the terminal model `sharp π` of an
`ExtensionSystem` is the terminal cokernel `terminal π` twisted by `D.character ^ (z + zε)`,
where `D.character` is the quotient character of `L.X` (trivial on `L.identity`, `−1` off
it), `z` is the dimension of the split centre of the connected group \(G\) and `zε` the
dimension of its `ε`-fixed part. This follows Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504), §4.4 and Appendix B, §B.5: on the outer coset the Aubert dual is
\((-1)^{z+m}\) times the signed sum over the `ε`-stable standard parabolics, the signs
carry the dimension `zε + (number of orbits)` of the `ε`-fixed split centre, and the
comparison with the twisted character of the terminal cokernel leaves the factor
\((-1)^{z+z_\varepsilon}\).

## The quotient character

In the namespace `Langlands.Aubert.Twisted.IndexTwo`, for an index-two subgroup `H` of a
group `X`:

- `character_sq`: `D.character ^ 2 = 1`.
- `character_pow_of_even`: `D.character ^ n = 1` for even `n`.
- `character_pow_of_odd`: `D.character ^ n = D.character` for odd `n`.

All three are checked pointwise, on `H` and off `H`.

## Twists

- `ExtensionData.isOpen_ker_character`: the kernel of the quotient character contains the
  open subgroup `L.identity`, so it is open.
- `twist_iso_of_eq_one`: the twist of a smooth representation by the trivial character is
  isomorphic to the representation (`SmoothRep.twistOneIso`).
- `twist_iso_of_eq`: twists by equal characters are isomorphic. The two openness proofs
  may differ, which is why this is stated separately.

## Parity of `z + zε`

For an `ExtensionSystem I` and every class `π`:

- `sharp_iso_terminal_of_even`: if `z + zε` is even, `sharp π` is isomorphic to
  `terminal π`. This is the case of the special orthogonal groups \(\mathrm{SO}(2n)\),
  \(n\ge2\), whose centre is finite, so that `z = zε = 0`.
- `sharp_iso_twist_of_odd`: if `z + zε` is odd, `sharp π` is isomorphic to the twist of
  `terminal π` by `D.character`.
- `character_sharp_of_vanish_on`: on tests vanishing on `L.identity`, the character of
  `sharp π` is `(-1)^(z + zε)` times the character of `terminal π`
  (`character_twist_of_vanish_on` from
  [IndexTwoCosets](../../Representation/Aubert/Twisted/IndexTwoCosets.md)).
- `character_eq_zero_of_odd`: **the twist is visible.** If `z + zε` is odd and `sharp π`
  is isomorphic to `terminal π`, then the character of `terminal π` vanishes on every test
  vanishing on `L.identity`: isomorphic admissible representations have equal characters
  (`Character.distribution_eq_of_equivariant`), so the character `c` on such a test
  satisfies `c = −c`. Hence, whenever this outer character is nonzero on some test, the
  twist cannot be omitted.

## Rank and the connected models

- `rank_eq_exponent`: `rank π` is `ConnectedSystem.exponent z (support π)`
  \(=z+(\operatorname{card}\iota-|\mathrm{support}\,\pi|)\), the exponent used by the
  connected models of [LocalConnectedAubert](LocalConnectedAubert.md).
- `models_rank_eq_connected`: let `C` be a `ConnectedSystem` on a local group `L'` with the
  same index type `ι`, and `τ` an irreducible class of `L'` whose cuspidal support index
  `C.support τ` has the same cardinality as `support π`. Then the rank of `π` in
  `I.models` equals the rank of `τ` in `C.models z`. This is how the rank of a class of the
  extension is read off from a constituent of its restriction to the connected group, once
  the two supports are known to have the same size. The theorem does not produce `τ` or
  prove the equality of sizes.

## The split rank-one test

`rankOne` treats `ι` empty with `z = 1` and `zε = 0`. These are the invariants of the split
torus \(\mathrm{SO}(2)\cong\mathrm{GL}_1\) with `ε` acting by inversion: its split centre is
the whole torus, of dimension one, and the fixed points \(\{\pm1\}\) of the inversion
contain no split torus. There are no simple roots, so the only index is `∅`. The theorem
proves, for every class `π`:

- `rank π = 1`, since the terminal degree `card ι − |support π|` is `0`;
- `sharp π` is isomorphic to the twist of `terminal π` by `D.character`, since
  `z + zε = 1` is odd;
- for every test `f` vanishing on `L.identity`:
  - `outer π f` is the natural twisted trace `naturalTrace … ∅` of the single term `∅`,
    evaluated at `outerRestriction f` (the sum in `outer_apply` has the single stable
    index `∅`, with orbit count `0`);
  - the character of `sharp π` at `f` is `−outer π f`, from `computes` with
    `(-1)^rank = −1`;
  - the character of `sharp π` at `f` is minus the character of `terminal π` at `f`.

So in this case the Aubert dual is the twist by the sign character of the extension, which
is what the §4.4 normalization gives for split \(\mathrm{O}(2)\). The Lean statement keeps the term of index `∅`
and the terminal cokernel as they are: it does not identify them with the restriction of
`π` or with `π` itself.
