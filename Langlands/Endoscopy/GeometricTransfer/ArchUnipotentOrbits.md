# Rational unipotent classes over the real and complex fields

`UnipotentRepresentatives G` consists of a finite set of unipotent
rational points meeting every rational unipotent conjugacy class of
$G$. Here `unipotentPoint` tests nilpotence of the difference from the
identity in every finite-dimensional algebraic matrix representation.
The theorem `exists_reps` gives such a family for a connected reductive
group over an `RCLike` field. This is a derived ingredient for the
finite conjugacy support condition of Mœglin–Waldspurger, vol. 1,
I.5.2, p. 121.

For a self-adjoint polynomially defined matrix subgroup $H$, the lemma
`matrices` starts with `nilpotentOrbitFiniteness` for the semisimple ring
of square matrices. Adding the identity to the finitely many nilpotent
representatives gives invertible matrices meeting all ambient unipotent
classes. Apply `LieProjection.finite_conjugacy` from `ArchOrbitOrthogonal`
to each of those matrices and take the finite union. This supplies a
finite subset of $H$ whose conjugates by $H$ cover its unipotent elements.

For general $G$ use `connectedReductiveSelfAdjointRealizationStatement`.
The rational-point and affine-point images agree by `range`, and the
closed immersion gives polynomial equations for this image. Pull the
finite set back by the injective rational matrix map and retain only
unipotent points. A representative needed for a unipotent element
survives this restriction because the conjugator lifts to a rational
point and unipotence is invariant under conjugation.
