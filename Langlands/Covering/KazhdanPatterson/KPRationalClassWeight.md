# Extending rational class values to orbital weights

The scalar-translate remainder in `KPCentralClassDifference` involves a weight
on the whole cover. For the ambient group one can express it using only values
on rational power classes. The following extension argument is internal to
this reformulation.

For a `KPGenuineOrbitFamily` of good elements $\gamma_i$ with distinct projected
classes, let $\kappa$ have central image and let $\varepsilon$ be a character
of the coefficient group. Given any family $w_i$ of complex numbers,
`KPGenuineOrbitFamily.exists_weight` defines $W$ by

$$
 W(\kappa(a)y^{-1}\gamma_i y)=\varepsilon(a)^{-1} w_i
$$

and by zero elsewhere. `KPGenuineOrbitFamily.disjoint` gives uniqueness of
$i,a$ even though the conjugator $y$ is not unique. Translation by $\kappa(b)$
multiplies $a$ by $b$, and conjugation changes only the conjugator. Both
operations preserve the complement of these translates. This proves inverse
character covariance and conjugation invariance, with nonzero values possible
only above the chosen projected classes. No continuity of the extension is
asserted.

`KPLeviClass.OnPowers n F` means that every class with nonzero $F$ has a
representative of the form $x^n$. Suppose the Levi $B$ has one block, $r>1$,
and `KPMezoAssumptionOne` holds. `KPTraceCoverData.exists_leviClassValue` chooses
one root for each class in the support and uses `powerOrbitFamily` on these
roots. The resulting extension $W$ satisfies `LeviOrbitalWeight` and induces
$F$ on all rational classes. Indeed, on the support this follows by construction.
If a rational class has nonzero induced value, its adelic projection is conjugate
to the projection of a chosen lift. `kp_isConj_rational_iff` and the single-block
hypothesis imply that the rational class is itself in the support.

Finally assume that the support is finite and that coefficient descent data
$D$ for $a,b$ satisfy `SmallerComparison`. For $P$ the distinct power classes of
scalar translates of nonidentity unipotents with chosen preimages $x_i$,
`D.power_difference` gives

$$
 n\sum_t b(t)F(t)-\sum_t a(t)F(t^n)
   =n\sum_{i\in P}(b(i)-a([x_i]))F(i).
$$

Apply `D.class_difference` with the extension above and $I(t)=F(t^n)$. The
linear sum has finite support by `finite_preimage_power`. All block translates
have the same power and in one block there are $n$ translations, so their sum
has the required normalization.
