# Weil evaluation on scheme-valued points

Let \(l/k\) be a finite field extension and \(G\) an affine group scheme
locally of finite type over \(l\). Write \(H=R_{l/k}(G)\). For a test
scheme \(T\) over \(k\), `weilTestPointsEquiv` is the group isomorphism
\(H(T)\simeq G(T_l)\) that pulls back a point and then composes it with
`weilEvaluation`. The equivalence is natural in \(T\).
`weilTestPointsEquiv_rational` identifies its specialization to the terminal
test with `weilRationalPointsEquiv` via the terminal comparison isomorphism.

The isomorphism is the adjunction between Weil restriction and scalar
extension used in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
§9.11. The proof uses the affine Weil restriction construction in
`AffineWeilRestrictionCounit` and its all-test representability theorem in
`WeilRestrictionRepresentabilityProof`. Its first step checks that the
underlying morphism of `weilEvaluation` agrees with that construction's
counit. For an affine test \(T=\operatorname{Spec} C\), base change is given
by the spectrum of \(l\otimes_k C\), with projection to \(T\) induced by
\(c\mapsto 1\otimes c\). Under `weilEvaluation_affinePointMap_of_tower`,
the scalar extension of this inclusion is the identity on the tensor
algebra. Thus the pulled-back point followed by evaluation is the
representing point on the spectrum of the tensor algebra. Applying this
calculation to the identity of the representing scheme gives
`weilEvaluation_hom_eq_counit`.

For arbitrary tests the proof gets bijectivity from representability.
Pullback is multiplicative because the pullback point equivalence identifies
it with precomposition by the pullback projection. Postcomposition with
`weilEvaluation` is multiplicative because evaluation is a group-scheme
homomorphism. The terminal comparison uses the same pullback projection to
identify scalar extension of a rational point with `baseChangeBasePoint`,
then applies `weilEvaluation_rationalExtend`.

The inverse all-test equivalence transposes a homomorphism \(D_l\to G\)
to `weilLiftHom`, a homomorphism \(D\to H\). Naturality follows by
applying the forward point equivalence, where the maps are ordinary
pullback and composition. Evaluating at the identity of \(D\) proves
that extension followed by `weilEvaluation` recovers the original
homomorphism. The rational-point formula follows from this equality
and naturality of scalar extension.
