# Extremal circle weights in exterior powers

`circleWeightSpace` is the subspace on which every circle element \(z\)
acts by \(z^m\) for the given integer \(m\). A basis of circle-weight
vectors computes each weight space by selecting its basis vectors of
that weight. The coordinate equations force the other coordinates to
vanish because distinct integer powers give distinct circle characters.
Tensoring two weight vectors adds their weights.

An exterior basis vector is indexed by a subset of the original basis
indices. Multilinearity gives it the weight \(\sum_{i\in s} w_i\). This
sum is bounded above by \(\sum_{w_i>0} w_i\). When every \(w_i\) is nonzero,
the only subset attaining that bound consists of all the positive
indices. Thus the weight space at the bound is a line in the exterior
degree equal to the number of positive indices. It is zero in all other
degrees.

This is the exterior weight calculation in Borel–Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
2nd ed., II.5.3, printed p. 41, evaluated along a circle for which the
positive root weights are strictly positive.
