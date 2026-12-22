# Theorem 3.7.A of Langlands–Shelstad from its steps

Module `Langlands.Endoscopy.TransferFactor.RelativeStepsReduction`.

The theorem `deltaZeroIndependenceReduction` proves `DeltaZeroIndependenceReductionStatement`
from `Langlands.Endoscopy.TransferFactor.RelativeSteps`. Assume the transport step
(`DeltaZeroTransportStatement`) and the three changes of choices for a fixed embedding
(`DeltaZeroSplittingChangeStatement`, `DeltaZeroADataChangeStatement`,
`DeltaZeroChiDataChangeStatement`). Then `DeltaZeroIndependenceStatement` holds: `deltaZero`
takes the same value at any two admissible choices `c`, `c'` for $(\gamma_H,\gamma_G)$.

The proof follows the order of Langlands–Shelstad's proof of Theorem 3.7.A (*On the
definition of transfer factors*, Math. Ann. 278 (1987), PDF p. 28, and the remark on
p. 29). First move to the embedding of `c'`, then change the remaining choices to those of
`c'` one group at a time. The step statements compare two choices only when both are
admissible, so most of the proof shows that the intermediate choices are admissible.

## Proof

Let `c`, `c'` be admissible (`IsQuasiSplitChoice`).

1. **Transport.** `DeltaZeroTransportStatement` gives `a`-data $a_0$, χ-data
   $\chi_0$, $\chi^W_0$ and splitting data $\sigma_0$ for the embedding data of `c'`.
   The choice `c₀ = { c' with` $a_0,\chi_0,\chi^W_0,\sigma_0$ `}` is admissible and
   `deltaZero c₀ = deltaZero c`.
2. **`a`-data.** Let `c₁` be `c₀` with the `a`-data of `c'`. Then `c₁` is admissible:
   - `aDatum` comes from `c'`; every condition that does not involve the `a`-data comes
     from `c₀`.
   - `deltaI` asks for a value of $\Delta_I$ for the `a`-data of `c'` and the $s_T$ of `c₀`.
     It is given by `exists_isDeltaIValue` from three pieces of `c'.deltaI` and one of
     `c₀.deltaI`. From `c'.deltaI`: the rational splitting, the transported `a`-data
     `aSc` and the splitting invariant of $T_{sc}$. These depend only on the `a`-data and
     the embedding. From `c₀.deltaI`: the `Aut(K/F)`-fixed restriction κ of $s_T$.
   `DeltaZeroADataChangeStatement` gives `deltaZero c₀ = deltaZero c₁`.
3. **χ-data.** Let `c₂` be `c₁` with the χ-data (`chi`, `weilChi`) of `c'`. Then `c₂` is
   admissible:
   - `chiDatum` and `chi_weilChi` come from `c'`, the rest from `c₁`, except `deltaIIITwo`.
   - For `deltaIIITwo`, take from `c₀.deltaIIITwo` the Galois-compatibility of the root
     pairings, the Γ-splittings, the χ-embedding cocycles $c_G$, $c_H$ for $\chi^W_0$
     and the cocycle $a_0$ with $c_H = j(a_0)\,c_G$. Also take the representatives
     `Λ, S, v₀, v₁` of each embedding, and for each $w$ the Weyl twist and its Tits
     element $m$.
   - For the χ-data $\chi^W$ of `c'`, put $a_G(w)=r_p(\chi^W)(w)\,r_p(\chi^W_0)(w)^{-1}$
     with the cochains `chiCochain` of `ChiEmbedding` for the same representatives, and
     define $a_H$ in the same way. Then $j(a_G)\,c_G$ and $j(a_H)\,c_H$ satisfy
     `IsChiEmbedding` for $\chi^W$: if $c_G(w)=j(r_p(\chi^W_0)(w))\,m\,s_0(w)$, then
     $j(a_G(w))\,c_G(w)=j(r_p(\chi^W)(w))\,m\,s_0(w)$ (`map_mul_inv_mul_eq`).
   - The condition `IsChiChoice` on the representatives does not involve the χ-data.
     The condition `IsWeilChiDatum` for $\chi^W$ comes from `c'`. This works because the
     root pairings of `c₀` and `c'` have the same set of roots, by `IsRootDatumOf` and
     `rootsH`, so `pairingRootFinset` agrees (`pairingRootFinset_eq_of_range_eq`).
   - The cocycle relating the new embeddings is $a_H\,a_0\,a_G^{-1}$:
     $j(a_H)\,c_H = j(a_H a_0 a_G^{-1})\,(j(a_G)\,c_G)$ (`map_mul_eq_map_mul_mul`).
   `DeltaZeroChiDataChangeStatement` gives `deltaZero c₁ = deltaZero c₂`.
4. **Splitting data.** `c₂` with the splitting data of `c'` is `c'` itself, by structure
   eta. So `DeltaZeroSplittingChangeStatement`, applied to `c₂` and `c'`, gives
   `deltaZero c₂ = deltaZero c'`.

Chaining the four equalities gives `deltaZero c = deltaZero c'`.

## Helper lemmas

- `pairingRootFinset_eq_of_range_eq`: two root pairings on the same index type with the
  same range of roots have the same `pairingRootFinset`.
- `map_mul_inv_mul_eq`: for a homomorphism $j:A\to M$ from a commutative group to a group,
  $g = j(y)\,m\,s$ implies $j(xy^{-1})\,g = j(x)\,m\,s$.
- `map_mul_eq_map_mul_mul`: $g_H = j(c)\,g_G$ implies
  $j(b)\,g_H = j(bca^{-1})\,(j(a)\,g_G)$.
