# The degree of cohomological duality at a cuspidal support size

Let $T$ be a maximal split torus of a connected reductive group $G$. Let
$I$ denote the retained simple roots of a standard Levi $M_I$. In
`Langlands.Aubert.General.RationalPointFamily`, `rationalBernsteinDegree T t`
is the natural number $\operatorname{rank}T-t$. The support parameter is
$t=|I|$. The formula at an arbitrary natural number uses truncated subtraction.
Only sizes of actual subsets occur in the support interpretation. The size
forgets the choice of Levi within that size and all the cuspidal representation
data. Many different Bernstein components may therefore have the same degree.

## Rank identities

`rationalBernsteinDegree_eq_shift` proves

$$
 d(|I|) = \operatorname{rank} X_k^*(G) + \texttt{rationalAubertDegree}(I).
$$

The first summand is `rationalCharacterRank G`, the rank of any split
component by `relativeRankIdentity`. The second is the number of removed
roots. The proof applies `relativeSimpleRootBasis` to the relative root
rank term of `relativeRankIdentity` and uses the cardinality bound on $I$.
In particular the cuspidal case retains the entire split centre shift.

`rationalBernsteinDegree_eq_levi` applies the same rank calculation to
`Standard.leviScheme` using `faceLeviRootEquiv` to count its simple roots.
It obtains $d(|I|)=\operatorname{rank} X_k^*(M_I)$.
`rationalBernsteinDegree_eq_splitComponent` identifies this with the rank
of every split component of $M_I$. For $t\le |K|$,
`rationalBernsteinDegree_in_levi` subtracts $t$ from the common split rank to
obtain $d(t)=\operatorname{rank} X_k^*(M_K)+(|K|-t)$. Thus the increase in the
centre shift cancels the decrease in Aubert degree under passage to $M_K$.

Over a nonarchimedean local field,
`Langlands.Plancherel.rationalImageRank_eq_rationalCharacterRank` compares
the actual valuation image lattice and the rational character lattice.
Each injects into the integral dual of the other, by the inclusion of the
image and the detection of nonzero characters by valuations. Both are finite
free, so the two rank inequalities give equality. Applying this to $M_I$
proves `rationalBernsteinDegree_eq_imageRank`. In particular the degree counts
the complex multiplicative coordinates in `rationalCanonicalUnramifiedCharacterCoordinates`.
These are lattice and coordinate calculations. They make no assertion about
Ext vanishing or the Krull dimension of an invariant algebra.

## Origin

* Bernstein, *Representations of p-adic Groups*, notes by Rumelhart,
  `bernstein-rumelhart-1992-representations`, SHA-256
  `267ace245a9a6e994c78756d82afa1dfba6cdbcc74d79705abdd576fd90c6a86`,
  §5.1, Theorem 31, p. 100 and the reduction to the unramified character
  torus of the cuspidal Levi on pp. 101–102. This motivates measuring the
  degree by the number of unramified parameters of that Levi.
* Cheng and Kaletha, `cheng-kaletha-2607-10660-v1`, folder SHA-256
  `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`, file
  `Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
  SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
  Definition 2.4.1, p. 10 and Theorem 2.5.1 and Definition 2.5.2, p. 12.
  They index the support by $|I|$ and write the degree as $d(t)$. The
  explicit formula and rank comparisons here are derived from the Library's
  root and character calculations.
