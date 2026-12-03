# Parahoric reduction and the algebraic action on the Moy–Prasad grades

`moyPrasadReductiveQuotientGradedRepresentation` proves
`MoyPrasadReductiveQuotientGradedRepresentationStatement` for the
constructed Lie filtration and every supplied reductive quotient of the
chosen depth-zero model's special fibre.

Over the maximal unramified extension, KP Corollary 8.5.13 identifies the
preimage of the unipotent radical with the strict positive-depth group.
Membership in that group is membership at some positive depth.
Reflection of integral points at that depth gives the equality
`Q.positivePoints = P.minimalCongruentMoyPrasadPlus h x 0` over the original
field, so the kernel description in `DepthZeroReduction` applies.
`moyPrasadLiePeriodic` supplies periodicity of the Lie filtration.

At nonnegative depth, conjugation extends to an action of the depth-zero
model on the depth model. Its special-fibre differential stabilizes the
sum of the images of the deeper tangent spaces. The quotient by this sum
identifies with the residue Lie grade by projected reduction. The extended
commutator factors through the model at the sum of depths. Differentiating
in the second variable shows that positive-depth points of the special
fibre act trivially on the quotient.

Each geometric point of the unipotent radical lifts by smoothness over the
Henselian maximal unramified integers to a section in the strict
positive-depth group, hence to a point from some positive-depth model.
Smoothness of the radical lets its geometric points detect triviality of
the restricted scheme action. Faithfully flat descent through `Q.projection`
gives a representation of the reductive quotient. Evaluating it on
`Q.parahoricReduction g'` in the projected reduction coordinates gives the
generic adjoint action on the class of each integral Lie vector.

Multiplication by a uniformizer power transports the Lie comparison to
arbitrary real depth. Left continuity and the lattice property give the
perfect residue pairing with the opposite-depth Lie grade. The dual
representation is the contragredient of that Lie representation, and the
pairing carries the coadjoint action to evaluation after the inverse
adjoint action. This gives the second comparison on parahoric
representatives.

## Sources

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
  Corollary 2.10.10 (p. 124), Corollary 8.5.13 (p. 317),
  Proposition 13.2.5 (p. 469), §§13.2.6 and 13.3.1–4 (pp. 470–471).
- Kaletha–Prasad, *Corrections and additions*, 1 November 2024,
  `kaletha-prasad-2024-corrections`, SHA-256
  `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
  §1.6 and Chapter 13.
