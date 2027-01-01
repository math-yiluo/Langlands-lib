# Dual norm criterion for the distinguished datum

`DescentDualDatumStatement` isolates the dual calculation of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.6.2, pp. 381–382, for the maximal term of vol. 2, VII.9.7,
pp. 931–932. It gives a sufficient condition for equivalence in the
matrix model of global endoscopic data.

Fix a simply connected quasi-split chart and an endoscopic torus `T`.
The assumptions `PinnedLift D₀ M` specify a dual torus embedding for
the given twist, identify the element of the distinguished datum with
the lift, and require that its centralizer in the dual group be
preconnected. These are geometric inputs. In particular the statement
does not construct the distinguished datum or prove connectedness.

For another datum `D`, `Represents` allows an initial dual conjugation
by `x` to put its element in the form `M.j z * M.lift`. The coordinate
`s` on the dual of the torus in the simply connected resolution is the
pullback of `z` on cocharacters along `T.R.r`. The hypothesis `Norms`
requires `s` to take value one on the sum of the coroots in each twist
orbit. The sum runs over one period of the individual root, with no
extra factor from the order of the ambient automorphism. Deriving these
equalities from a full root subsystem is a separate step.

The conclusion gives a point `t` on the original dual torus with
`z = t / T.dualTwist t`. In this convention `(M.j t)⁻¹ * x` is the
equivalence from `D` to `D₀`. It conjugates the entire Weil extension.
More precisely, the ambient dual group has trivial centre and the
extension of `D₀` is the subgroup of the ambient L-group commuting
in the matrix coordinate with its element. Both outer automorphism
groups are trivial. This identifies the class of the datum and leaves
the multiplicities of torus and chamber parameters to be determined.
