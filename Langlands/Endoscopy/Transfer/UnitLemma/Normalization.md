# The unit equation with neutral centralizers

`UnitNormalizationStatement` compares `Spherical.UnitMatches` with a form of
the equation in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (MW), I.2.4, pp. 34–35, for the tests of I.6.4, p. 165.
This is a derived comparison for given charts, measures, levels and factors
over a nonarchimedean local field of characteristic zero. It does not assert
the transfer of the units.

## Values of the two tests

At the chosen source origin the unit `U.test 1` is the indicator of $K=U.K$.
The normalization of the Hecke identity uses `U.mass`, which says that $K$
has volume one for `D.dg`. Write $L=V.L$ and $i=$ `E.includeCenter`. For
`A : Actions V`, the auxiliary test satisfies

$$
 A.\mathrm{unit}(i(c)z)=\chi(c)^{-1}\quad(z\in L),\qquad
 \{y:A.\mathrm{unit}(y)\ne 0\}=i(C(F))L .
$$

These values follow from the inverse character in `E.testSpace S.χ` and
`A.isUnit`. The test is the unique element of that space satisfying `V.IsUnit`.
Here `A` is supplied. The assertion of uniqueness does not construct the
convolution actions. The character on the source is trivial on the full
rational stabilizer of every match by the transformation law and nonvanishing
of the factor there.

## Fixing the scalar

The factor $b$ on `N.Pairs E` takes values in $\mathbb C^\times$.
`IsAbsolute P n b` prescribes its ratios by `P.relative n` for the given
corrected convention `n`, before multiplication by the discriminant quotient.
`RelativeAgreement B.relative P n` prescribes the same ratios for `B.Δ`.
If there is a match, the statement asks for equality of the values of the
two factors at one such pair. It concludes `B.Δ = b` even when the domain
is empty.

This isolates the scalar comparison used in MW I.6.3 (13), p. 164. There the
two normalizations agree with $\Delta_{II}$ on common reference pairs under
the stated large characteristic hypothesis. The comparison here assumes
agreement on a pair when needed. It does not construct such a pair, identify
geometric cycles with `P`, or assume that $\Delta_{II}$ is one.

## The equation

Take any source test $f$ with the indicator values above and any auxiliary
test $g$ satisfying `V.IsUnit`. Write $d_G(p)$ and $d_H(\delta)$ for the
positive square roots of the discriminants at $p$ and at the projection of
$\delta$. Let $O^0_p$ denote `orbital` with the measure `D.neutral p`,
character `D.ω` and no discriminant. The statement equates `UnitMatches B U A`
with the conjunction of the following requirements.

* `N.CompatibleMeasures D S` holds. This includes source and target coherence
  and, for each matching pair, `N.LocalTransfer D S`, which transports the
  neutral measures on a neighborhood of the identity by the local isogeny
  in a common diagram.
* Every $\delta$ in `N.rows E` has a finite set of representatives $R$ for
  its rational matching classes. For **every** such $R$ and stable
  transversal $T$ upstairs,

$$
 d_H(\delta)\,\mathrm{SO}_{\delta,T}(g)
 = d(\theta^*)^{1/2}
   \sum_{p\in R}
      b(\delta,p)\,[Z_G(p;F):G_p(F)]^{-1}\,d_G(p)\,O^0_p(f).
$$

Here $\mathrm{SO}$ is `stableOrbitalIntegral`, a sum of raw integrals with
the integrating group downstairs. The left side uses the discriminant at
the row representative. `N.twistRoot` is $d(\theta^*)^{1/2}$, `D.index p`
is the rational index in the formula, and `N.extend E b` extends the factor
by zero. Empty rows retain the equation with zero right side.

The comparison comes from multiplying the raw row by $d_H(\delta)$, which
cancels the denominator in `deltaIV`, then using the component index
identity in `Transfer.OrbitalStatement`. It applies to general levels in the
charts. The choice of hyperspecial models, the volume of the subgroup of
$H(F)$ for `S.dg`, and the geometric normalization of the factors remain
separate data in the unramified application.
