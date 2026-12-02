# Constant terms of partial Eisenstein series over standard Bruhat cells

Module `Langlands.Global.AdelicBruhatCellConstantTerm`, namespace
`Langlands.Global.StandardParabolicFamily`. Let `fam` be a standard parabolic family of `G`, and
let `P = P_I` and `Q = P_J` be standard parabolics. The module compares rational double cosets
`Q(F) m P(F)` with Weyl double cosets `W_Q w W_P` and computes the constant term
along `Q` of the partial Eisenstein series over a set of Bruhat cells, for the standard Bruhat
data of `(P, Q)` (`StandardBruhatConstantTermData`, module
`Langlands.Global.AdelicStandardBruhatConstantTerm`).

## Rational and Weyl double cosets

`exists_rationalImage_mul_iff_mem_doubleCoset` uses the following data.

- a Coxeter system `cs` on the relative Weyl group that realizes the root action
  (`IsRelativeWeylCoxeterRealization`)
- Sets of simple roots `P`, `Q` whose root sets are the indices `I`, `J`
- Rational normalizer points `n`, `m` of the maximal split torus

It states that `n ∈ Q(F) m P(F)` (inside `G(𝔸)`, with `P(F)`, `Q(F)` the rational images of the
standard parabolics) if and only if the Weyl element of `n` lies in the double coset
`doubleCoset cs Q P w_m = W_Q w_m W_P`.

Proof. The last item of `standardParabolicPointsStatement_proof` (module
`Langlands.GroupScheme.Rational.StandardParabolicPointsProof`) gives a bijection `e` from Weyl
double cosets `W_Q \ W / W_P` to rational double cosets `P_Q(F) \ G(F) / P_P(F)` of the standard
parabolic points. For a rational normalizer point `n`, `e` sends the double coset of its Weyl
element to the rational double coset of `n`.

- On the Weyl side, equality of double cosets in `W_Q \ W / W_P` is membership in `doubleCoset`.
  Here `W_Q`, `W_P` are the standard subgroups of `cs` by the last clause of the realization.
- On the rational side, the rational images of the standard parabolics in `G(𝔸)` are the images
  of the standard parabolic points under the injective map `principalPoint F G`
  (`rationalImage_eq_map_range` and the compatibility `parabolic_eq` of the family). So equality
  in `P_Q(F) \ G(F) / P_P(F)` is the existence of `x ∈ Q(F)`, `t ∈ P(F)` with `n = x m t` in
  `G(𝔸)`.

## Invariance of the twisted function

`parameterTwist_rationalImage_mul` shows that the twist `φ_λ = φ · heightPower λ` is left
invariant under `P(F)` when `φ` is left invariant under `U_P(𝔸) M_P(F)`
(`parabolicQuotientSubgroup`). The rational image of `P` lies in `U_P(𝔸) M_P(F)`
(`rationalImage_le_parabolicQuotientSubgroup`), and the height power is left invariant under
`P(F)` (`heightPower_rational_mul`).

## The constant term over a set of cells

`StandardBruhatConstantTermData.constantTerm_cellSeries` uses the following hypotheses.

- Standard Bruhat data `b` of `(P, Q)`
- A subgroup `K` with the Iwasawa property for `P` (`hKI`) and for the minimal standard
  parabolic (`hKmin`)
- A continuous `φ`, left invariant under `U_P(𝔸) M_P(F)`, and a parameter `λ`
- A summable majorant for `eisensteinTerm φ λ g c = φ_λ(γ_c g)` on every compact set, giving
  locally uniform absolute convergence at `λ`
- A set `D ⊆ G(𝔸)` and a finite set `S` of indices with `x n_w y ∈ D ↔ w ∈ S` for
  `x ∈ Q(F)`, `y ∈ P(F)`, where `n_w` is the chosen rational lift `b.lift w`.

It states that the constant term along `Q` of the partial series `cellSeries (fam.p I) D φ_λ`
is `∑_{w ∈ S} b.summand hKmin w φ λ`. When `D = Q(F) n_w P(F)`, this is the constant term of
the part of `E(φ, λ)` over `P(F) \ P(F) n_w⁻¹ Q(F)`. It equals the single Bruhat summand
`E^Q_{Q_w}(M(w, λ)φ_{P_w}, wλ)` of Lapid (2011, §6, Proposition 4), in its region of absolute
convergence.

Proof. It applies `constantTerm_cellSeries_eq_of_measurable` (module
`Langlands.Global.EisensteinConstantTerm.CellSeries`) to `Φ = φ_λ`, `V = U_Q`, the
representatives `b.lift` (`b.isDoubleCosetRepresentatives`), and the target intersection
parabolics of the pieces of `b` as `Q'_w` (`geometry.rationalImage_right`). The steps follow
the proof of `eisensteinConstantTerm_of_convergence_of_unfolding` (module
`Langlands.Global.EisensteinConstantTerm.Reduction`) for the full series:

1. `φ_λ` is continuous, left invariant under `P(F)` (`parameterTwist_rationalImage_mul`), and
   left invariant under `U_P(𝔸)` (`heightPower_unipotent_mul`).
2. The bound `B₀`. `exists_isCompact_mul_mem` gives a compact `C_V ⊆ U_Q(𝔸)` with
   `U_Q(𝔸) = U_Q(F) C_V`. The convergence hypothesis on the compact set `C_V g` gives a summable
   `β`. For `v = δ v₀` with `δ ∈ U_Q(F)` and `v₀ ∈ C_V`, `tsum_out_mul_left` removes `δ ∈ G(F)`
   from the series of absolute values. So `∑'_c ‖φ_λ(γ_c v g)‖ₑ ≤ ∑' β`.
3. `hB` is `geometricLemmaUnfolding` (module
   `Langlands.Global.EisensteinConstantTerm.GeometricLemmaUnfoldingProof`) for the source and
   target intersection parabolics of each piece. When the unfolded lower integral is finite, it
   gives integrability of the intertwining integrand of the constant term of `φ_λ` along the
   source unipotent radical, and the identification of the unfolded integral with that
   intertwining integral.
4. Twist matching. `b.intertwiningValue hKmin w φ λ` is the intertwining integral of the
   constant term of `φ` along the unipotent radical of the source intersection `P_w`, twisted by
   the height power of `P_w` at the restriction of `λ`. That height power is the height power of
   `P` at `λ` (`heightPower_restrict` with `b.sourceIwasawa`). It is left invariant under the
   unipotent radical of `P_w`, so it comes out of the constant term
   (`subgroupConstantTerm_mul_invariant`). Hence `b.intertwiningValue` agrees with the integral
   of step 3.
5. The constant term of the partial series is therefore
   `∑_{w ∈ S} ∑'_{c ∈ Q_w(F) \ Q(F)} b.intertwiningValue hKmin w φ λ (γ_c g)`, and the inner
   sum is `b.summand hKmin w φ λ g` by definition.

## Sources

- Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), pp.309–331 (`lapid-2011-asymptotic-inner-product-truncated-eisenstein`),
  §6, Proposition 4 (p.321) and p.322.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024) (`bernstein-lapid-2024-meromorphic-continuation-eisenstein`), Lemma 6.10
  and (6.17).
- Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series* (1995)
  (`moeglin-waldspurger-1995-spectral-decomposition`), II.1.7.

The double-coset bijection `W_Q \ W / W_P ≅ P_Q(F) \ G(F) / P_P(F)` is Borel–Tits §5.20
(`borel-tits-1965-groupes-reductifs`), the last item of `StandardParabolicPointsStatement`.
Restricting to a set of cells uses the same unfolding for each term in that set.
