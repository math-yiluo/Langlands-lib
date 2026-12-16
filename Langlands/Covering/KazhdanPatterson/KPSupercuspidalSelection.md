# Cuspidal selection at a finite place

`KPSupercuspidalSelectionStatement` in `Langlands.TraceFormula.DiscreteSeriesSelection`
is proved by `kpSupercuspidalSelection`. Let $K$ be a number field, $v$ a finite place,
$n=r+1$, and $ρ$ an irreducible admissible square-integrable supercuspidal representation
of $\mathrm{GL}_n(K_v)$ on a complex vector space in `Type`. There is a Schwartz–Bruhat
function $φ$ with vanishing constant terms satisfying `IsKPSelectionTest v r ρ φ`.
It is supported on the determinant unit subgroup. Its orbital integrals on regular
elliptic elements near the identity are nonzero for all the compatible measures in
that definition. Among generic unitarizable irreducible admissible representations
only unramified unitary determinant twists of $ρ$ up to equivalence can have nonzero
distribution on $φ$.

## Construction

This internal refinement of `BaseChange.supercuspidalCuspFormReduction` records the
normalization of its particular coefficient, then applies `kpSelectionSlice`.

* `BaseChange.SupercuspidalCutoff.cutoffFun_normalized` treats a scalar multiple
  of the coefficient $g\mapsto ℓ(π(g^{-1})s)$ on the window
  $0\leq \operatorname{ord}(\det g)<n$, extended by zero. Multiplication by central
  elements of determinant order zero preserves the window and acts by the inverse
  central character. A central translate of an element of the window has determinant
  order zero only if the original order is divisible by $n$, hence zero. The proof
  compares the determinant norm and order using `Plancherel.fieldOrderUnits_toAdd`.
* `BaseChange.supercuspidalNormalizedCuspForm` works in positive rank over any
  nonarchimedean local field of characteristic zero in `Type`. It chooses a smooth
  dual vector separating $s$ from zero, then uses the associated form to produce a
  coefficient with nonzero self trace. Dividing by this trace gives a normalized
  cuspidal pseudo-coefficient annihilating all inequivalent irreducible admissible
  representations with the given central character. The orbital calculation follows
  `SupercuspidalCuspFormReduction`. Apply `exists_characterValue_inv_ne_zero` with
  elliptic character nonvanishing from square-integrable transfer. With the identity
  extension and identity intertwiner, `supercuspidalCoefficientEllipticOrbital`
  evaluates the window integral as a character value times the self trace. The
  trace cancels, and `determinantWindowOrbitalIntegral` would force that character
  value to vanish if the orbital integral were zero.
* At $v$ square integrability supplies a unitary central character. The annihilation
  property gives selection at that character. The Fourier cutoff in `kpSelectionSlice`
  now gives the required test, preserving vanishing of all constant terms.
