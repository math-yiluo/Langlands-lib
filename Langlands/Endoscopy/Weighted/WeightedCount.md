# Counting integral double cosets with Arthur weights

This is a discrete expression for a single ordinary term in the local
integral of Halleck-Dubé, §16, pp. 149–150. It extends the unit mass
calculation in `Langlands.Endoscopy.ActionOrbital` to include the
height weight. It uses the quotient measure on the left by the stabilizer
and the square-root discriminant of the ambient group.

Write $x$ for the representative, $H$ for its stabilizer, $T$ for the largest
compact subgroup of $H$ and $K$ for the integral subgroup of the ambient
group $G$. The measures on $H$ and $G$ give $T$ and $K$ mass one. For each
double coset in $H\backslash G/K$, take a representative $g$. Its
contribution to `LieSumData.weightedCount` is zero unless
$\operatorname{Ad}(g^{-1})x$ belongs to the integral Lie lattice.
Otherwise the contribution is

$$
  [T:H\cap gKg^{-1}]\,
  \operatorname{vol}\bigl(\operatorname{conv}\{Y_P(Hg)\}_P\bigr).
$$

The index occurs as a multiplier. The mass of the image of $gK$ in
$H\backslash G$ is the mass of $K$ divided by the mass of the intersection.
The intersection is compact by closedness of $H$ and open in $H$. It lies
in $T$, so $T$ is open as well. The relative index formula for Haar
measure identifies the reciprocal intersection mass with the displayed
index.

For `LocalLieFamily.count`, the model supplies $K$ and the normalized
centralizer measure supplies $T$. Right multiplication by $K$ preserves
the lattice condition. A parabolic factor in an Iwasawa decomposition of
$g$ still works for $gk$ when $k\in K$, so each height and hence the hull
volume is unchanged. This proves constancy on each open double coset
in the quotient.

`LocalLieFamily.unitTerm_eq_count` multiplies the real value of this
count by the square-root discriminant. The proof writes the integrand
as the complex image of a nonnegative locally constant real function.
It partitions the quotient into countably many disjoint open pieces
and applies countable additivity of the nonnegative integral. The sum
is taken in the extended nonnegative reals before conversion to the
reals. An infinite sum converts to zero, as required by the convention
for the total Bochner integral of a nonintegrable nonnegative function.
The formula does not assert finiteness of the contributing double cosets
or convergence of the sum.
