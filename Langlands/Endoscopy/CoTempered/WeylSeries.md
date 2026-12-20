# Transport of the compact series by a Weyl representative

AGIKMS, Theorem 6.5.1, Steps 1–4 (pp. 114–117), uses induced representations
on both sides of each horizontal arrow before identifying the translates at
zero. This construction makes the change of inducing data explicit in the
compact picture. It uses the pullback convention of §1.7.

For a lift $w$ carrying the Levi of $D$ to the Levi of $E$, let $a$ be the
resulting conjugation isomorphism. `Series.along` pulls the original smooth
representation, its norm maps, and its family of unramified characters back
by $a^{-1}$. Continuity of the projection, closedness of the target parabolic,
and an Iwasawa decomposition for the same compact subgroup are required at
the target. When $D=E$, `Series.translate` uses the data already available.
In this case `translate_family` identifies the resulting family with
$w\pi_s(m)=\pi_s(w^{-1}mw)$ by unfolding the twist and character transport.

`exists_flat_translate` gives flat extensions through all sections of the
translated induction. `holomorphic_translate` applies the compact test
criterion to this target. Its hypothesis is analyticity at zero for every
flat input against every algebraic functional on the compact restriction
of the output.

`Series.model` uses the actual Levi subgroup, the projection and inclusion
of the semidirect decomposition and the half modulus of the same parabolic.
The lift on this model acts on the Levi by $a$. Given a normalized operator
$R$ at zero and an inducing equivalence $e:w\pi_0\simeq\pi_0$, `identify`
induces $e$ pointwise. By `identify_map` its underlying map is the parabolic
map of $e$. `operator_generic` identifies the self-map in the classification
coordinates with `Lift.selfMap`, namely induction of $e$ after $R$. These
identities follow by unfolding the section maps. The choice of representative,
normalization of $R$ and pairing convention for $e$ are inputs.
