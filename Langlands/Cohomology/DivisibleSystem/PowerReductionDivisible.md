# Divisible systems from scalar-power reduction systems

The module `Langlands.Cohomology.DivisibleSystem.PowerReductionDivisible` builds
\(\ell\)-divisible systems (`DivisibleSystem`, Milne, *Étale Cohomology*, Chapter V, §1,
`milne-1980-etale-cohomology`) from inverse systems that look like reductions of a flat module
modulo powers of a scalar.

## A generic construction

Let \(C\) be an abelian category, \(\ell\) a natural number and \(T : \mathbb N^{op} \to C\) a
tower. Write \(\ell^n\) for multiplication by \(\ell^n\) (`powSMul`). Section `Generic` assumes:

- `hzero`: \(\ell^m\) kills \(T_m\);
- `hw`, `hc`: for \(n \le m\), the transition \(T_m \to T_n\) is a cokernel of \(\ell^n\) on
  \(T_m\);
- `hflat`: \(T_{a+b} \xrightarrow{\ell^a} T_{a+b} \xrightarrow{\ell^b} T_{a+b}\) is exact.

The inclusion \(T_r \to T_s\) for \(r < s\) (`inclusion`) is the map out of the cokernel
\(T_r = T_s/\ell^r\) induced by \(\ell^{s-r}\). Composed with the projection \(T_s \to T_r\) it is
\(\ell^{s-r}\) (`map_inclusion`). It is a monomorphism (`mono_inclusion`): by `hflat` the kernel
of \(\ell^{s-r}\) on \(T_s\) is the image of \(\ell^r\). The sequence
\(0 \to T_r \to T_s \to T_{s-r} \to 0\) is short exact (`shortExact`). It receives a morphism from
the exact sequence \(T_s \xrightarrow{\ell^{s-r}} T_s \to T_{s-r}\), which is an epimorphism on
the first term and the identity on the others. `divisibleSystem` assembles these data with
`DivisibleSystem.ofFlat`; its tower is \(T\) (`divisibleSystem_tower`).

## Towers from a uniformizer

Section `Refinement` works in an \(R\)-linear abelian category for a commutative ring \(R\) and
a scalar \(\varpi \in R\). Let \(L : \mathbb N^{op} \to C\) be a tower with:

- `hL : IsPowerCokernelSystem ϖ L (· + 1)`: for \(n \le m\), \(L_m \to L_n\) is a cokernel of
  \(\varpi^{n+1}\);
- `hflatL`: on \(L_k\), \(L_k \xrightarrow{\varpi^\alpha} L_k \xrightarrow{\varpi^\beta} L_k\)
  is exact whenever \(\alpha + \beta = k + 1\).

The interpolated system `refinedPowerSystem ϖ L` of
`Langlands.Cohomology.DivisibleSystem.PowerReductionRefinement` has degree \(N\) equal to
\(L_N/\varpi^N\). Its degree \(0\) is zero (`isZero_refinedPowerSystem_zero`), and its degree
\(k+1\) is isomorphic to \(L_k\) (`refinedSuccIso`, from `hL`). Hence every degree is zero or
isomorphic to a level of \(L\) (`refinedPowerSystem_obj_cases`), and `hflatL` passes to every
degree (`refined_flat`).

For a natural number \(e\), `tower ϖ L e` is the interpolated system read off at the multiples
of \(e\): its degree \(m\) is degree \(em\) of `refinedPowerSystem ϖ L`. Assume `he`:
\((\ell : R)\) is associated to \(\varpi^e\). Then \(\ell^n = u\varpi^{en}\) for a unit \(u\)
(`exists_unit_pow`). Scalars that differ by a unit kill the same morphisms
(`smul_comp_eq_zero_iff`) and give the same exactness (`exact_units_smul_iff`). So the hypotheses
of the generic construction hold for `tower ϖ L e`:

- `tower_powSMul_eq_zero`: \(\varpi^{em}\) kills the cokernel of \(\varpi^{em}\)
  (`smul_pow_cokernel_eq_zero`), so \(\ell^m\) kills degree \(m\);
- `tower_map_eq_zero`, `towerIsColimit`: by
  `PowerReductionRefinement.refinedPowerSystem_isPowerCokernelSystem`, the interpolated
  transition from degree \(em\) to degree \(en\) is a cokernel of \(\varpi^{en}\), hence of
  \(\ell^n\) (`CokernelCofork.isColimitOfIsColimitOfIff'`);
- `tower_flat`: `refined_flat` with \(\alpha = ea\), \(\beta = eb\) in degree \(e(a+b)\).

`towerDivisibleSystem ϖ L hL hflatL ℓ e he` is the resulting \(\ell\)-divisible system; its tower
is `tower ϖ L e` (`towerDivisibleSystem_tower`).

For \(e > 0\) and a functor \(F : C \to D\) into a category with limits of shape
\(\mathbb N^{op}\), `towerLimitIso` identifies \(\lim (L \circ F)\) with
\(\lim (\texttt{tower ϖ L e} \circ F)\). The first step is
`PowerReductionRefinement.refinedPowerLimitIso`, which identifies the limit over \(L\) with the
limit over the interpolated system. The second step restricts that limit along the initial
functor \(m \mapsto em\) (`PowerReductionRefinement.initial_of_le_reindex`, since \(n \le en\)).

## Mathematical origin

The \(\ell\)-divisible systems are Milne's (*Étale Cohomology*, Chapter V, §1). The section
`Generic` follows the construction of `DivisibleSystem.ofFlat` used for Harris's coefficient
systems in `Langlands.Shimura.PEL.HarrisTaylorCMCoefficientDivisible`. The section `Refinement` is
the standard reduction from a uniformizer \(\varpi\) to \(\ell = u\varpi^e\) for a complete
discrete valuation ring \(\mathcal O\). An inverse system of flat
\(\mathcal O/\varpi^{n+1}\)-modules gives an \(\ell\)-adic system by reducing its terms
modulo \(\ell^m\), which agrees with reduction modulo \(\varpi^{em}\). SGA 4½, *Rapport sur la
formule des traces*, 2.11 (`deligne-1977-sga4-half-cohomologie-etale`) defines
\(E_\lambda\)-sheaves by replacing \(\mathbb Z/\ell^n\) with \(\mathcal O_\lambda/\pi^n\).
The section `Refinement` relates such \(\varpi\)-adic systems to the \(\ell\)-adic systems that
`DivisibleSystem` describes.
