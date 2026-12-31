# Coroot projections at a single depth

`MotionIntegral.CorootStable` requires zero and closure under integral linear
combinations and under the brackets with the ambient coroots. This version
of the interpolation argument in `SubsystemMotion.Compatible` needs no
filtration away from a single lattice. It also applies to a linear
subspace invariant under those coroot brackets.

For the projections and their application assume `WaldspurgerGood N (ringChar k)`
and `Module.finrank ℤ D.X ≤ N`. For a chosen root, bracket first with its coroot to kill the toral part.
The chosen coefficient is multiplied by two. To remove another root, choose
a coroot whose two eigenvalues differ by a unit, subtract the unwanted
eigenvalue from its bracket operator and divide by the difference. Good
residue characteristic makes all divisions integral, including the final
division by two. This proves `CorootStable.project`. Subtracting the sum of
the root projections gives `CorootStable.toral`.

For `stable_pullback` assume also `C₀.NormalizedBy W` and `C₀.Restricts C h j`.
Pull back the ambient origin lattice `C₀.splitBound 0 0` by the adjoint
action of the image under $j$ of a point integral in the smaller origin
model. The restriction identifies the two toral Lie algebras, so all
ambient coroots come from the smaller Lie algebra. Equivariance of the
differential and the smaller model's lattice test give the ambient lattice
bound for the transformed coroots. Normalization of the ambient chart
allows `SubsystemMotion.splitBound_lie` at depths zero and zero, so the
bracket of such a transformed coroot with any lattice vector belongs to
the lattice. This proves coroot stability of the pullback.
