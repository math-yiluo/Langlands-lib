# Rational descent of a position: reduction to two inputs

The theorem `facetPositionDescentReduction` proves
`FacetPositionDescentReductionStatement` (module
`Langlands.Endoscopy.Weighted.FacetPositionDescentInputs`). It derives
`FacetPositionDescentStatement` from `FacetSubgroupCarryStatement` and
`FacetTameRepresentativeStatement`.

Write $\Omega$ for the separable closure of $F$, $\nu$ for its valuation, $E$ for the
generated tame field and $p$ for the residue characteristic. The subgroup carry gives a
position $w$ and a rational point $m$ of the subgroup such that $n' = i(m)n$ carries $v$
in $C$ to $w$ in $A = C.\mathrm{rechart}(g)$. Let $\bar n$ be the geometric point of $n'$.
The proof shows that the root values and restricted character values of $w$ are tame.
It replaces $w$ by the tame position $u$ given by the tame representative and checks
that $u$ is admissible for $s$ and still carried.

## Auxiliary lemmas (namespace `PositionDescent`)

The proof uses `Facet.primeDen_add` from [FacetVertex](FacetVertex.md): a sum of two
rationals with denominators prime to $p$ has the same property, since the denominator
of a sum divides the product of the denominators.

- `tame_of_bounds`: let $\kappa_j$ be finitely many values in $\mathbb R\cup\{\infty\}$,
  each infinite or a rational with denominator prime to $p$. If the rationals $d$ with
  $d\le x$ are exactly those with $d\le\kappa_j$ for all $j$, then $x$ has denominator
  prime to $p$. Otherwise every $\kappa_j$ would be strictly above $x$. The minimum of
  $x+1$ and rationals $e_j$ with $x<e_j\le\kappa_j$ would then be a rational above $x$
  satisfying all the bounds.
- `val_tame`: a nonzero element of $E$ lies in a single-root stage $U(\varpi_e)$ with $e$
  prime to $p$ (`TameFrame.exists_mem_adjoin_root`). So its value is in
  $\frac1e\mathbb Z$ (`Denominator.stage_addValuation`), a rational with denominator
  dividing $e$.
- `smul_expand_of_fix`: an automorphism $\sigma$ of $\Omega$ fixing $E$ acts on split
  coordinates coefficientwise: $\sigma\cdot C.\mathrm{expand}(X,z) =
  C.\mathrm{expand}(\sigma\circ X,\sigma\circ z)$. Choose a tame operator $\tau$ realized
  by $\sigma$ (`LiftGrade.exists_realizedBy`). As $\sigma$ is trivial on $E$, $\tau$ is
  also realized by the identity. The tangent condition of `Chart.Realizes` for the
  identity shows that the lattice map of $\tau$ does not move the toral coordinates.
  The tangent condition for $\sigma$ then gives the toral part, and `Chart.Realizes.tame`
  the root part.
- `coords_mem_of_fixed`: if a geometric Lie vector is fixed by all automorphisms fixing
  $E$, all its split coordinates are fixed by them. By the previous lemma and the
  injectivity of the chart, they lie in $E$
  (`InfiniteGalois.fixedField_fixingSubgroup`).
- `toral_bound_iff`: a lower bound for $\nu(Y(\chi))$ holds for all characters $\chi$
  once it holds on a set spanning the character lattice. This follows by induction over
  the additive subgroup generated (`Submodule.span_int_eq_addSubgroupClosure`), using
  $\nu(a+b)\ge\min(\nu a,\nu b)$ and $\nu(-a)=\nu(a)$.
- `rootDepth_le_iff`: the root bound $d - v(\alpha_a)\le y$ is $d\le y+v(\alpha_a)$, also
  for $y=\infty$.
- `tame_of_fixed_bound`: let $v$ be tame and $Z$ a geometric Lie vector fixed by all
  automorphisms fixing $E$. If $C.\mathrm{splitBound}\,v\,d\,Z$ holds exactly for $d\le x$,
  then $x$ is tame. A finite set $s$ spans the character lattice
  (`Module.Finite.fg_top`). With the two previous lemmas the bound becomes finitely many
  conditions. They are $d\le\nu(Z_\chi)$ for $\chi\in s$ and
  $d\le\nu(Z_a)+v(\alpha_a)$ for $a\in R$. The coordinates lie in $E$, so each such
  value is infinite or tame (`val_tame`, `Facet.primeDen_add`), and `tame_of_bounds` applies.
- `smul_adjoint`: $\sigma\cdot\operatorname{Ad}(h)X=\operatorname{Ad}(\sigma h)(\sigma X)$
  (`adjoint_naturality`).
- `smul_rational`: the geometric point of a rational point is Galois fixed, because the
  composite of $\sigma$ with the structure map $F\to\Omega$ is that map.
- `character_fixed`: if $\sigma h = h$, then $\sigma$ fixes the value of every rational
  character at $h$ (`Gm.affineUnitsEquiv_naturality`).

## The main proof

1. **Transfer of bounds.** Apply the bounds of `Chart.CarriesTo` to
   $\operatorname{Ad}(\bar n^{-1})Y$. Then $A.\mathrm{splitBound}\,w\,d\,Y$ holds if and
   only if $C.\mathrm{splitBound}\,v\,d\,(\operatorname{Ad}(\bar n^{-1})Y)$ does.
2. **Tame root values.** The root vector of $A$ at $a$ is $\operatorname{Ad}(g)$ of that
   of $C$. By `Chart.splitBound_root_iff` and step 1, $d\le w(\alpha_a)$ if and only if
   $C.\mathrm{splitBound}\,v\,d\,Z$, where $Z=\operatorname{Ad}(\bar n^{-1})
   \operatorname{Ad}(g)\,C.\mathrm{root}\,a$. The vector $Z$ is fixed by every
   automorphism fixing $E$, by `smul_adjoint`, `Chart.Realizes.tame`, the hypothesis on
   $g$ and `smul_rational`. Since $v$ is tame (admissibility), `tame_of_fixed_bound`
   shows $w(\alpha_a)$ is tame.
3. **Tame restricted character values.** For a rational character $\chi$ the height
   condition of `Chart.CarriesTo` reads $\nu(\chi(g)) + h = (w-v)(\chi|)$. Here
   $\chi| =$ `LeviHeight.restrict C.p C.L χ` and $h$, the value of `valuationHeight`, is
   an integer. The unit $\chi(g)$ is fixed by all automorphisms fixing $E$
   (`character_fixed`), so it lies in $E$ and $\nu(\chi(g))$ is tame (`val_tame`).
   Hence $w(\chi|)=\nu(\chi(g))+h+v(\chi|)$ is tame.
4. **Tame representative.** `FacetTameRepresentativeStatement` gives a tame position $u$
   with the same values as $w$ on the roots and on the restricted characters.
5. **Conclusion.** The bounds of $A$ at $u$ and at $w$ agree, since they only depend on
   root values (`Chart.splitBound_eq_iff`). The height condition only involves the
   restricted character values. So $n'$ carries $v$ to $u$. For admissibility,
   `Chart.Realizes.position_iff` for $A$ reduces the $s$-position of $u$ to the Galois
   stability of the bounds of $A$ at $u$. By step 1 and
   $\operatorname{Ad}(\bar n^{-1})(\sigma Y)=\sigma\operatorname{Ad}(\bar n^{-1})Y$, it is
   the Galois stability of the bounds of $C$ at $v$. That holds by
   `Chart.Realizes.position_iff` for $C$, as $v$ is a $t$-position. The tameness of $u$
   comes from step 4. The depth $r$ is unchanged, and its denominator is prime to $p$
   by `t.Admissible v r`.
