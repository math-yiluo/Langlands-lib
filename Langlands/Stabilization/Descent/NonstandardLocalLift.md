# Isolating a rational class in local descent

In *Stabilisation de la formule des traces tordue*, vol. 1, III.7.7,
p. 408, Mœglin and Waldspurger lift a stable test at the distinguished
rational class through invariant descent, arranging vanishing at the
other classes. Vol. 2, VII.9.7, p. 932, invokes this argument for the first
descended test. `NonstandardLocalLiftStatement` gives an algebraic sufficient
condition for this local step using the orbital rows of VI.5.6.

Fix two local nilpotent parameters and a system of measured rows. A test
on the first Lie algebra belongs to `rationalKernel` if, for all real \(c\)
sufficiently near zero and all rows at common value \(c\), the orbital
integral at each rational representative on the first side vanishes.
For `stableKernel` only the sum over the representatives has to vanish.
`InvariantGerm` and `StableGerm` are the two quotients of the first test
space. They use only the rows at common values. Interpreting these as
germs on the full regular correspondence requires the common parameter
property.

`Branches` supplies a finite index set \(Y\) with distinguished member \(b\),
an auxiliary orbital quotient \(I\), and maps \(T_y\) from \(I\) to the stable
germs. A descent map \(d\) from \(I\) to invariant germs has image containing
the fixed vectors of a group \(\Gamma\) modeling the component action.
The identity transfer condition says that if \(d(t)\) is represented by
\(f\), then \(T_b(t)\) is the stable germ of \(f\).

The first assertion gives a surjective stabilization map \(\pi\) induced
by the identity on tests, with \(T_b=\pi d\) for every such system.
For the second assertion assume \(\Gamma\) is trivial and `Separates`
holds. For every \(y\ne b\), this last condition supplies an endomorphism
\(m\) of \(I\) and scalars \(a_i\) with \(T_i m=a_i T_i\) for all \(i\)
and \(a_b\ne a_y\). Then \(T_b\) has a linear section annihilated by
all \(T_y\) for \(y\ne b\).

The separation condition models the effect of a cutoff distinguishing
two classes on descended germs. Its geometric construction, the description
of the image of descent and triviality of the component group remain
hypotheses for application to particular groups.
