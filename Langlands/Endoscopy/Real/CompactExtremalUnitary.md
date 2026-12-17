# Local normalization for two unitary blocks

`normalize_unitary` is an internal conditional reduction for the auxiliary real places in the setting of AGIKMS, Appendix E.3, and the unitary product in Mok, §2.4. Its direction is

$$ N = c\,S\circ T\circ\mathrm{classOf},$$

where $N$ is the twisted distribution, $S$ the stable form on the orbital quotient, and $T$ a linear transfer between orbital quotients. `Normalized` gives $c=1$, equality of the two fields of `LocalFormPair.ofTransfer N S (T.comp A.classOf)`, and a source test where the stable value is nonzero. The proportionality input allows arbitrary $c\in\mathbb C$. No product comparison, finite-place comparison, or normalized real transfer identity is used.

Let the positive block sizes be $p,q$, $n=p+q$. The [datum](MixedUnitaryAlternant.md) includes both embedding characters and opposite image parities. Order the combined angular powers decreasingly as $m$. With $s=\binom n2$ and $L=s+n+2$, the gap hypothesis is $m_i-m_j>4(L+1)s$ for every $i<j$. All central shifts and all weights of the datum satisfying this inequality are allowed.

## Spectral inputs

Use the [angular principal series](AngularPrincipalSeries.md) with upper triangular induction and right translation. In `MinimalAction`, $\ell$ is the pinned [Jacquet functional](ComplexJacquetIntegral.md) and the Whittaker twist preserves $\ell$. The character at $\delta=kJ^{-1}$ uses $\pi(k)\pi(J^{-1})T_{\rm Wh}$. Here $J$ is the signed antidiagonal starting with $+1$, $\theta$ is `glTwist` for complex conjugation, and the additive character is $\psi_{\mathbb R}(x)=\exp(2\pi i x)$ pulled back by trace.

* `JacquetLocalCoefficientStatement` gives a lower-level analytic target for the rank-one input. For $a>b$, $d=a-b$, and the highest vector $f$ restricting to $k_{11}^d\det(k)^b$, it requires $\ell(\pi(J)f)\ne0$ and

  $$ \ell(f)C(d)=G(d)\ell(\pi(J)f),\qquad G(d)=2\pi/d,\quad C(d)=G(d)i^d.$$

  The values of $\ell$ here are `jacquetFunctional psiC`, defined by continuation with Euclidean area. The proposed identity comes from the rank-one compact intertwining value and pinned local coefficient in [CompactExtremalPhase](CompactExtremalPhase.md). It requires an independent integral calculation, including the continuation and nonvanishing. `rankOne_of_jacquet` uses minimal-type multiplicity one, `scalar_eq_jacquetRatio` and the evaluated ratio $G/C$ to deduce `RankOnePhaseStatement`.
* In general degree, the rank-one value and [long-element factorization](CompactTypePhase.md) give `PhaseAt m`. `MinimalAction.scalar` identifies that value with `jacquetProduct m` by counting the crossings of each weight. This comparison does not use the endoscopic entries.
* `CompactSpectrum` uses finite-dimensional complex multiplicity spaces for the dominant weights $k$. The required dimension is `kostantMultiplicity k m`. Its application needs compact restriction by Iwasawa, Frobenius reciprocity and the weight multiplicity formula. The induced operators must square to the central value $(-1)^{(n-1)\sum m_i}$ and on the extremal multiplicity space must carry the action in `MinimalAction`. This includes existence of the normalized intertwiner and minimal vector and compatibility of the two actions. The coefficients are traces, extended by zero at nondominant weights. [CompactTypeSupport](CompactTypeSupport.md) gives support, growth and multiplicity one under these inputs. `CompactSpectrum.coefficients` takes the trace of the computed scalar on the one-dimensional space at $m$.
* `Restricts` asks for [regular restriction](CompactExtremalRestriction.md) of this same trace expansion to the twisted character $X$ for every choice of representatives of the regular chart. This is the harmonic analysis input relating the compact expansion to the twisted character. Off the regular set the circle tests used there vanish on a neighborhood.

## Geometric inputs and passage between distributions

In `RegularPatches`, choose representatives of the class of $\operatorname{diag}(z)J^{-1}$ at every regular tuple. Regularity means unit modulus and distinct squares. The same representative is used for $X$ in `Restricts` and the local Weyl formula. The [patch hypotheses](CompactExtremalLocalization.md) include shrinking available tests, the individual orbital row coefficients for the selected rational class, angular measure change, the two Weyl integrals, integrability, and continuity within the regular set. Identifying the actual orbits with the chart, the rational preimages with the sheets of the signed square map and the stable classes with the shuffles is required when supplying these data. `Matching.IsTransfer` supplies the orbital equalities separately.

For each shuffle, `packetProduct` evaluates both stable packet sums at the corresponding blocks of $((-1)^{n-1}z_i^2)_i$. The orbital entry is $\epsilon (I_{\rm new})^{-1} II\, III^{-1} IV$. `density` uses this entry times the angular Jacobian divided by the full determinant ratio, then times the two packet values. The actual Artin entries including measures must satisfy `Absolute` on each assignment and the individual discrete characters must satisfy `Individual` in both blocks. The [factor, packet and shuffle calculations](MixedUnitaryFactors.md) in `ReductionStatement` are separate hypotheses. `density_eq` reassociates the finite products to use `geometric_eq_closed` and identifies the descending doubled staircase with $2r$ for $r=(n-1,\ldots,0)$. The resulting expression is

$$ (-i)^{\sum_i (n-1-2i)m_i}(\prod_i z_i)^{n-1}\frac{A_m(z)}{A_{2r}(z)}, \qquad A_v(z)=\det(z_i^{v_j}). $$

`chartLimits_of_transfer` recovers both densities on the same tests. [Normalization](CompactExtremalNormalization.md) applies `SeriesStatement`, `WallExtensionStatement` and `PolynomialStatement` to pass from the regular comparison to cleared coefficients. These remain analytic and polynomial obligations. In particular the passage does not extend an identity across the two sets of walls by assumption about singular values.

## Two singleton blocks

`pairWeights` sorts the two embedded powers. For gap $2k+1$ with $k\ge12$, `normalize_singletons` recovers the normalization, the signed extremal value $(-1)^k(-i)$ and the square $-1$. `phaseAt_two` uses the rank-one input directly. `pair_eq` takes the two terms of a sum over `Fin 2` and applies the [binary calculation](MixedUnitaryBinary.md) to both orders of the eigenvalues. The application requires the actual regular patch formulas with precisely `pairEntries` and `pairPacket`, the compact spectrum and restriction, the three Fourier and wall inputs, orbital transfer and proportionality. The general shuffle calculation and the higher-rank factorization are absent from this specialization.
