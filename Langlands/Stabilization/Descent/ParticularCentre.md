# Central origins in the coordinates of a particular triplet

`PrenormParameters.ParticularCentreStatement` concerns a number field and
an actual triplet `X` satisfying `Triplet.Particular`. The chart `L` is
linked to the given twist by `D : TwistedInnerForm X.twist L`. The statement
asks for `StableParameters.FullCentre` on the coordinates of each
`M : Model A D`, where `A` is a frame of `L`. Thus if a family `P` has
`P.source = M.coords`, equality transports the conclusion to `P.source`.
The statement assumes the model and makes no assertion about an arbitrary
`StableParameters.Coordinates`.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.2, pp. 380–382, identify pinned origins up to geometric
conjugacy with the twisted centre in (1) and give connectedness in (2).
They specify the particular diagrams on p. 382. Vol. 2, VII.3.3, p. 790,
applies this construction over number fields and uses the equality
$W(\mu)=W^{\theta^*}$ on the central image. The formulation here takes
all geometric origins before the Galois fixed point test.

* The origins `Origin A` form the quotient of the geometric centre by
  its image under $1-\theta$. Finiteness is expected from semisimplicity
  of the restriction of scalars of the given simply connected group.
* In VII.1.1, p. 749, the Weyl action on the contracted product fixes
  $[1,e]$. In the chosen trivialization `M.present_mk` sends this class to
  the conorm of a central representative of $e$.
* For each such representative the adjoint automorphism equals that at
  the pinned origin. In particular its connected centralizer is unchanged.
  The equality of Weyl groups means `M.central (M.present 1 e) = ⊤`,
  using `M.central_iff` to read the subgroup on actual normalizer lifts.

These are the three conclusions of `FullCentre`. No rational lifting of
an arbitrary geometric origin or claim about a localization fibre is
included. This module states the result.
