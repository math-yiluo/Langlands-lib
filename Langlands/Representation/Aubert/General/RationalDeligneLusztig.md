# Deligne–Lusztig cohomology on a rational support category

For a connected reductive group over a nonarchimedean local field, choose
a maximal split torus, a generic cocharacter and a linear order on the
simple relative roots $S$. In `Langlands.Aubert.General.RationalPointFamily`,
`rationalDL` takes a smooth complex representation of the rational points
to the [cochain complex](DeligneLusztigComplex.md) for the standard
parabolics. `rationalDLCohomology` takes its categorical cohomology in
any degree $q\geq 0$. Both constructions are covariant.

Bernstein, Bezrukavnikov and Kazhdan, *Deligne-Lusztig duality and
wonderful compactification*, `bbk-1701-07329-deligne-lusztig-duality`,
PDF SHA-256 `b4d7e169c2116d536827229d92c72e10d16697edf3477358bef10b32267562c6`,
§1, pp. 1–2, display defining $DL$, footnote 1 and Theorem 1.1,
index terms by parabolic corank. Here a set $s$ of $q$ removed roots
indexes the normalized induction of the normalized Jacquet module for
$P_{S\setminus s}$. In degree zero this gives the term for the whole group.
The differential uses the signed quotient maps of the standard complex,
with the same order for all terms, maps and quotients. This is the
covariant side of the comparison. Theorem 1.1 applies it to the smooth
contragredient. In cochain indexing, the shift $[z]$ on the derived Hom
side sends its degree $q+z$ to degree $q$, where $z$ is the split rank of
the centre. This module computes the $DL$ side independently of any
comparison with derived Hom.

Fix a support $I$ and put $m=|S|-|I|$, implemented by `rationalAubertDegree`.
The following conclusions apply on the full category `rationalAubertSupport`
for $I$, including smooth objects of infinite length.

* Above $m$, every indexing Levi has fewer than $|I|$ simple roots.
  It cannot contain an associate of $I$ because association preserves
  cardinality. `rationalSupportCategoryJacquetVanishing` and
  `StandardComplex.degree_subsingleton_above` therefore give
  `rationalDL_subsingleton_above`.
* `rationalDLCohomology_isZero` proves vanishing in all degrees other than
  $m$. Below $m$ it converts the concrete exactness of
  [canonicalRationalCorrectedTheorem36](CanonicalRationalCorrectedTheorem36Proof.md)
  into categorical exactness. Above $m$ the middle term itself vanishes.
* In degree $m$ the next term vanishes, so `rationalDLCohomologyIsoSharp`
  identifies cohomology naturally with the terminal quotient.
  `rationalDLCohomologyIsoAubert` then composes with the inverse of
  [rationalAubertSupportIso](RationalAubertSupportIso.md) to identify the
  result with `rationalAubertFunctor` on all maps in that category.
  These arguments include $m=0$.
