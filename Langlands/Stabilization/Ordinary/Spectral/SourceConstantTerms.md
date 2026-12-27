# Proper source constant terms and central translation

Arthur, *A stable trace formula III*, §3, Proposition 3.1(a) and
(3.1), pp. 29–30 and 33–34, treats cuspidality by proper descent.
In the proof of Lemma 4.3 in §4, pp. 56–57, cuspidality eliminates
induced terms. Compare Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VIII.2.2 after (1), pp. 957–958,
on central averaging, and VIII.4.4 (1), p. 975, the argument on
p. 977 and (6) on p. 978. This module supplies the source coordinates
for the joint kernel used in `ConstantTermDecay`.

## Central elements at a common regular point

Let $M$ be a source space over a nonarchimedean local field, with
identity automorphism. The rational centre comparison identifies
elements of the centre of $M(F)$ with points of the scheme centre.
`sourceSmul` uses this identification to multiply regular points by
elements of a central subgroup. The height in `ordinarySourceChart`
is additive under this multiplication. If the identity on neutral
centralizer points preserves their Haar measures at each translate,
`CentralTranslation.source_orbital` cancels this change of index
against left translation of the test. This gives
`ordinarySource_translation`.

For a source Levi $R$ with chart $j$, take a regular point $p$ of
$R$ such that $j(p)$ is strongly regular in $M$. The identity twist
implies that $z\in Z(M(F))$ is fixed by conjugation by $j(p)$.
`LeviCoordinates.fixed_le_levi` in `NestedLevi` puts the entire
fixed subgroup in the image of the Levi. The rational lift $w$ of
$z$ is central by injectivity of the Levi embedding. Applying the
centre comparison in $R$ gives `lift_center_at_regular`. Central
multiplication preserves regularity in both spaces, and the origin
formula for the chart gives $j(wp)=zj(p)$. The result
`translate_common_regular` only needs the lift when a common
regular point has been supplied.

## The family of normalized restrictions

Assume characteristic zero and `DescentLaws`. `sourceFamily` takes
all proper `SourceLevi` data, retaining the given lower orbit
parameters and using `SourceLevi.constant` from `LocalCoordinates`.
On compact orbital quotients this normalized restriction $c_R$
satisfies
$$
  e_p c_R = e_{j(p)}
$$
at every common regular point. These lower evaluations separate
classes by `SourceRestriction.eq_of_eval`. This proves
`sourceFamily_separates`.

Suppose the centralizer measures are compatible as above for all
central points of $M$. If $c_R[g]=0$, the value of the restriction
of $g(z^{-1}\,\cdot)$ at $p$ is the orbital integral of $g$ at
$z^{-1}j(p)$. This is again a common regular image, so the value
vanishes. Separation proves `sourceConstant_translate` and hence
stability of the joint kernel under the full centre in
`sourceFamily_stable`.

Finally `EpsilonBound.induced` is the span of pullbacks of linear
forms through these proper constant terms. After pullback to compact
tests, each generator annihilates the joint kernel by definition.
`induced_annihilates_sourceFamily` extends this conclusion to the
span. This last argument needs no compatibility of centralizer
measures under translation.
