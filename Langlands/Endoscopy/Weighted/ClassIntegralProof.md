# Proof of the integral expansion at one surviving class

The theorem `classIntegral` proves `ClassIntegralStatement`, the integral
expansion of J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §4.4, for one original rational class, in the form stated on the
page of `ClassIntegral`. Write $T$ for the given
`ClassDescent.IntegralData`, $G$ for the centralizer group with action on
$V$ and point $X$, $H$ for the covering group acting on the Lie algebra
$Y$, $e:G\to P.R.G$ for the embedding and $r:R\to G$, $J:H\to G$ for the
maps from the rational Levi factor and the cover. For a class $c$ of
`(C.A y).orbit x`, $a_c$ is `RefinedUnit.rep r (C.A y).π ((C.A y).X x) c`
and $z_c$ is the covering point `T.z c`.

The proof combines four results.

1. `classRestriction` (the Library's proof of `ClassRestrictionStatement`),
   applied to the unit data `T.A`, the
   comparison hypothesis and the realization, the embedding $e$, the
   point $X$, the set $k$, the stabilizer identity, the Haar measure on
   $G$ and its quotient measure, the unit mass, the pushed subgroup
   measures, the support condition and the test comparison, writes
   `C.integral ⟨y,x⟩` as the twisted discriminant factor of `T.A.σ` times
   the integral against `T.m.ν` of the orbit test of $X$ times the
   restricted weight.
2. For each class $c$, `CentralProjection.normalizedHaar`, applied to the
   normalization `T.normalization c` and to the stabilizer comparison given
   by `RefinedUnit.chartStabilizer` from the equivariance of the projection,
   its injectivity on the orbit of $X$ and `T.point c`, shows that
   `MatchedHaar J (stabilizer G X) (stabilizer H (z c)) a_c (T.m.ν) (T.ν c)`
   is nonempty; the proof uses a chosen element.
3. `refinedUnit` (the Library's proof of `RefinedUnitStatement`), with these
   matched measures, the triviality of
   the character on $e\circ J$, the covering weights `(T.faces c).weight`
   described by `T.height`, and the integrability `T.integrable`, writes the
   restricted integral as the sum over $c$ of
   $\omega(e(r(b_c)))$ times the integral against `T.ν c` of the orbit test
   of $z_c$ times `(T.faces c).weight`, where $b_c$ is the transporter of
   $c$. The left invariance of the weight under $e(r(b))$ that it needs
   holds because $e\circ r$ is the inclusion of the rational Levi factor
   (`T.incl`), whose range lies in the Levi subgroup $P.M$
   (`ClassDescent.levi`), and the weight is left $P.M$-invariant
   (`ClassDescent.UnitData.left`).
4. `LieDescentRow.Faces.integral` evaluates, for each $c$, the Lie
   discriminant factor of $z_c$ times this integral as
   $\sum_L$ `(W L).scalar * (W L).D.term (W L).m (C.classes y L ⟨x,c⟩)`.

After distributing the discriminant factor over the sum, the twisted
discriminant factor is replaced by the Lie discriminant factor of $z_c$
(`T.disc c`) and step 4 is applied in each summand. Since $e\circ r$ equals
`(C.A y).incl`, the character value $\omega(e(r(b_c)))$ is
$\omega$ of `(C.A y).transporter x c`, which gives the stated right-hand
side.
