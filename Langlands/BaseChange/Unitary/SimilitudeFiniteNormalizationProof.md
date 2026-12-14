# Construction of normalized matching measures

`Langlands.BaseChange.Unitary.similitudeFiniteNormalization` proves `SimilitudeFiniteNormalization`.

`isSimilitudeRegularAt_of_rational` propagates regularity at the stabilizing place to every finite place. Choose the two lists of representatives from the matching condition there. Away from the prescribed place its comparison flag is true, so the two sums agree. By `similitudeUnitStableSum` there are only finitely many places where positivity of the ordinary sum is not guaranteed. Adjoin these to the original retained set.

For any enlargement, keep both local systems at every retained place. At an omitted place the common sum is a positive real $c$, since the prescribed place was retained. Apply `similitudeLocalMatchScaling` with $c$. The lemma `normalize_sum` factors the reciprocal out of the sum over the chosen representatives and cancels $c$, giving one on each side. Assemble the resulting systems using the original levels and cutoff, which depend only on the tests and the datum.
