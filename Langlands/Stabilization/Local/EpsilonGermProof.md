# Local calculation of the defect

`Epsilon.epsilonGerm` proves `EpsilonGermStatement`, following
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.4.4, pp. 975–977. Its three conjuncts are `interpolation`, `exceptional`
and `localDefect`.

## Interpolation

`interpolation` writes $K$ for `vanishing A F`, the compact classes vanishing
locally for the filter `F`. Composing the family `D` with the transpose of the
quotient map $A.Q\to A.Q/K$ gives a linear map from the dual of the local test
quotient to `Dist B`. Flipping its arguments assigns to each `f : B.Q` an
element of the bidual of the local quotient. Finite dimensionality identifies
this bidual with the quotient (`Module.evalEquiv`), and a linear section of the
quotient map turns the result into a compact class `φ f`, linearly in `f`. A
distribution in `geometricAt A F` annihilates $K$, so it factors through the
quotient, and its value at `φ f` is the prescribed value `D τ f`. This is the
choice of a compact function with prescribed values on the finite-dimensional
space of distributions at the class on p. 976.

## Exceptional classes

`exceptional` uses the first assertion of `Weighted.OrdinaryShalikaLaws` at a
single class `z`: the distributions in `supportedOn B q {z}` are exactly the
annihilator of `vanishing B (regularNear B q {z})`. A vector lies in a subspace
if and only if every functional of its annihilator kills it
(`Subspace.dualAnnihilator_dualCoannihilator_eq`). Intersecting over `z ∈ X`
gives the stated description of `tests00 B q X`. The empty intersection is the
whole space.

## Cancellation of the proper terms

`GermData.cancel` proves equation (3) of p. 976. Write $D=I^{\mathcal E}-I$ for
`IE - I` and $g$ for the bottom Shalika projection `shalikaProjection A p {y}`.
For `f ∈ tests00 B q X` it shows that eventually on `equisingularNear A p {y} E`
$$
 D(\gamma,f)=D(g\gamma,f).
$$
It first compares the ambient terms `gE γ f` and `g γ f`. If the ambient class
lies in `X`, the range conditions of the two expansions put `gE γ` and `g γ` in
the distributions supported at that class, and `exceptional` makes both values
zero, as on p. 976 for classes meeting the exceptional set. Otherwise the
hypothesis `comparison` gives the eventual equality. This neighborhood is
intersected with those of the two expansions and of the finitely many
identities `lowerGerms`. There the intermediate terms agree: `lowerGerms`
replaces `hE l γ` by `h l γ`, and `lowerIntegrals` applies to this element of
the range of `h l`. Subtracting the two expansions leaves the defect evaluated
on the bottom Shalika projection.

## The local representative and lifting

`localDefect` applies `interpolation` to the defect with the filter
`regularNear A p {y}`, whose local quotient is assumed finite-dimensional in
`LocalDefectStatement`. The ordinary Shalika projection takes values in
`geometricAt A (regularNear A p {y})`, so the defect at $g\gamma$ is given by the
interpolant $\varphi(f)$. The testwise identity of the projection then gives
$g\gamma(\varphi(f))=\gamma(\varphi(f))$ near the class. Combined with (3)
this is (2).

For the lifting step of p. 977, let `τ` be supported at the class. The lifting
part of `OrdinaryShalikaLaws` for `A` at `{y}`, applied to the detecting set `V`,
gives a regular combination `γ` in `regularSpan A V` with `g γ = τ`, lying in a
prescribed member of `nearClasses A p {y}`. This member is chosen so that (3)
holds for equisingular distributions and the assumed germ identity
`R (g γ) = R γ` holds. Since `regularSpan A V ≤ supportedOn A p E`, the lift is
equisingular. Hence
$$
 D(\tau,f)=D(g\gamma,f)=D(\gamma,f)=R(\gamma)=R(g\gamma)=R(\tau).
$$
