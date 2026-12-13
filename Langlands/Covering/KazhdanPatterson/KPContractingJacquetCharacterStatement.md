# Local Jacquet character comparison along contracting translates

`KPContractingJacquetCharacterStatement` states two forms of Casselman
comparison for the standard upper block parabolic over a characteristic-zero
nonarchimedean local field. Write \(x\) for a fixed tuple of regular semisimple
blocks, \(z\) for the tuple of scalar matrices with scalars \(a_i\), and
\(y_j=z^jx\). The normalized absolute values of the scalars increase strictly
in block order. The shape has at least one block. Write \(h(y)\) for the
positive half modulus `T.leviHalfModulus B` for `LocalFieldData.ofInstances`.

* For a central cocycle with coefficients in the `n`-th roots of unity,
  positive `n`, local splitting data and a faithful coefficient character,
  take an admissible genuine smooth representation. For all sufficiently
  large natural `j`, for every lift of the block embedding of \(y_j\), an
  ambient distribution character value \(b\) implies admissibility of the
  normalized covered Jacquet module and a local distribution character value
  \(h(y_j)^{-1}b\) there on the covered Levi.
* For an admissible smooth linear representation with admissible normalized
  Jacquet module, for all sufficiently large `j`, given ambient and Levi
  character values \(b,d\) at the embedding and the tuple respectively,
  \(b=h(y_j)d\).

Neither assertion requires irreducibility. They concern local values in the
sense of `JacquetLanglands.HasCharacterValue`. This file gives no proof.

The origin of the comparison is the Iwahori contraction trace argument in
`BaseChange.KappaJacquetLocalCharacter` with trivial intertwiner. Conjugation
on upper entry blocks has a factor \((a_i/a_k)^j\) for \(i<k\), tending to
zero, and the inverse contracts the lower blocks. This suggests using small
congruence subgroups and their local lifts. To obtain existence of the Levi
value on the cover one needs trace comparison also for nearby Levi points,
then a passage from sufficiently small coset tests to all tests supported in
a Levi neighborhood. This additional conclusion goes beyond a comparison of
two supplied values. The unnormalized trace must be multiplied by the inverse
half modulus for normalized coinvariants. Projection identifies conjugation
on the lifted radical with conjugation on the linear radical, explaining the
same linear modulus in both formulas.
