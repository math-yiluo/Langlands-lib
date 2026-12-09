# Splittings of the Steinberg pushouts over the integral points in tame degree

Let \(F\) be a nonarchimedean local field with valuation ring \(\mathcal O\), and \(n\) an integer
invertible in the residue field. This module shows that the special linear Steinberg pushout
`steinbergPushoutCocycle hc ρ` of \(\mathrm{SL}_{r+1}\) (type \(A_r\), rank \(r\)) splits over
\(\mathrm{SL}_{r+1}(\mathcal O)\) for
every \(r\), when the coefficients have exponent \(n\) and \(\rho\) sends every torus defect to a
Steinberg symbol trivial on pairs of units. At a finite place of a number field prime to \(n\) this
is the splitting of the local Kazhdan–Patterson cover over the integral points (D. Kazhdan and
S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), Proposition 0.1.2, source ID
`kazhdan-patterson-1984-metaplectic-forms`), for the pushout of the special linear group
\(\mathrm{SL}_{r+1}\) of \((r+1)\times(r+1)\) matrices.

## Generic local statement

- `swapSteinbergSymbol B` is the symbol \((a,b)\mapsto B(b,a)\).
- `valuation_eq_one_of_mem_integer_units`, `mem_integer_units_of_valuation_eq_one`: the units of
  the valuation ring are the units of valuation one.
- `mem_powers_of_valuation_sub_one_lt`: if \(n\neq0\) in the residue field, a unit \(a\) with
  \(v(a-1)<1\) is an \(n\)-th power (from the Library's `mem_powers_of_principalLevel_one`, Hensel's
  lemma).
- **`exists_integralSplitting_steinbergPushout hn htame hA hc ρ B hρ hB hO`**: for
  \(n\neq0\) in \(F\) and in the residue field, \(a^n=1\) for all \(a\in A\),
  \(\rho(\text{defect}_\alpha(a,b))=B(a,b)\) for every root \(\alpha\) and units \(a,b\), and
  \(B(a,b)=1\) when \(a,b\) have valuation one, there is a homomorphism
  \(s:\mathrm{SL}_{r+1}(O)\to\) (the extension of `steinbergPushoutCocycle hc ρ`) with
  \(s(x)\) projecting to \(x\), for any subring \(O\) with \(y\in O\iff v(y)\le1\).
  The proof splits by rank.
  - \(r=0\): \(\mathrm{SL}_1\) is trivial and \(s=1\).
  - \(r=1\): `rankOnePushoutIntegralSplitting` (module
    `Langlands.Covering.KazhdanPatterson.RankOnePushoutIntegralSplitting`) for the swapped symbol
    \(s(a,b)=B(b,a)\). Its hypotheses hold: \(\rho\) sends the defect at \((a,b)\) to
    \(B(a,b)=B(b,a)^{-1}=s(a,b)^{-1}\) (`SteinbergSymbol.swap`); \(s\) is trivial on pairs of units
    by `hB`; and \(s(a,b)=B(a,b)^{-1}=1\) when \(v(a-1)<1\), since then \(a=u^n\) and
    \(B(u^n,b)=B(u,b)^n=1\).
  - \(r\geq2\): the Library's `tameIntegralSection` (module `TameIntegralSection`) applied to the
    pushout. Its two hypotheses on the root–coroot power defects come from
    `steinbergPushout_rootCorootPowerDefect_eq_one_of_symbol` (defects at pairs of units are
    \(B(a,b)=1\)) and `steinbergPushout_rootCorootPowerDefect_eq_one` (defects at principal units,
    which are \(n\)-th powers by `mem_powers_of_principalLevel_one`). The resulting section over the
    integral points of the valuation ring is restricted to \(\mathrm{SL}_{r+1}(O)\).

## At the tame finite places of a number field

For a number field \(K\) with a primitive \(n\)-th root of unity and a finite place \(w\) with
\(|n|_w=1\):

- `mem_kpNumberFieldIntegralRings_iff`: `kpNumberFieldIntegralRings (.inl w)` is the valuation
  ring of the valuation of the completion.
- `mem_finitePlaceUnits_of_valuation_eq_one`: units of valuation one are local units.
- **`exists_kpFinitePlaceTameSplitting hζ w hw hc ρ hcoeff`**: if \(\rho\) sends every torus defect
  at \((a,b)\) to the inverse of the place pairing, `(kpNumberFieldPlacePairing hζ (.inl w) a b)⁻¹`,
  then `steinbergPushoutCocycle hc ρ` splits over
  `integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings (.inl w))`. This is
  `exists_integralSplitting_steinbergPushout` with \(B\) the arithmetic Hilbert symbol
  `finitePlaceSteinbergSymbol w hζ`: by `kpNumberFieldPlacePairing_apply` and
  `SteinbergSymbol.swap` the inverse of the place pairing at \((a,b)\) is this symbol at \((a,b)\),
  and it is trivial on pairs of local units at a place prime to \(n\)
  (`finitePlaceSteinbergSymbol_units`). Residue-field invertibility of \(n\) is
  `natCast_residue_finitePlaceCompletion_ne_zero`.
