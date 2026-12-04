# The isolated source nearby stalk on the tame infinity chart

`isZero_sourceNearbyStalk_of_isZero_targetNearbyStalk` applies the compactification form of
Laumon's isolated-support lemma, `IsolatedNearbyCyclesSummandStatement`, to a bounded
constructible complex on a strict chart. The map of charts `h` lies over the trait, has a
compactification, and its strict generic map is proper. The source point is closed. On a
neighbourhood of it, the nearby stalks of the complex vanish at every other geometric point with
the same image in the target special fibre. The compactified direct image computes the nearby
cycles of the strict direct image. Restriction from its stalk at the target point to the nearby
stalk at the source point is then a split epimorphism. So if the target stalk is zero, the
source stalk is zero as well. The theorem accepts a separate structure map `f` with
`h ≫ g = f` and substitutes it for the composite.

For the tame infinity chart, the nearby cycles of the arithmetic generic direct image and of the
strict chart direct image agree (`tameInfinityGenericDirectImageNearbyIso`). Both direct images
are pulled back to the geometric generic fibre by weakly étale base change. There they agree,
because both inputs are pullbacks of the same complex on the arithmetic chart. The generic and
special inclusions are shared by the two nearby-cycles models.

`boundedConstructible_tameInfinityKernel` shows that the zero-extended tame Fourier kernel on the
arithmetic chart is bounded constructible. The Kummer and Artin–Schreier lines are bounded
constructible, and this property is preserved by derived inverse image, derived tensor product
and extension by zero.

`TameInfinityKernelOffOriginVanishing` is the vanishing of the nearby stalks of the tame kernel
at every geometric point of the strict special chart other than the origin.
`isZero_tameInfinitySourceStalk_of_vanishing` derives the source-origin conclusion of
`TameFourierInfinityNearbyVanishingStatement` from three hypotheses:
`IsolatedNearbyCyclesSummandStatement`, the target-origin vanishing
`TameInfinityGenericNearbyStalkVanishing`, and `TameInfinityKernelOffOriginVanishing`. The
off-origin vanishing verifies the isolation condition on the support in the special fibre over
the target origin: in this fibre the support is contained in the source origin. The condition
asks only that the nearby stalks vanish at the other geometric points of the fibre near the
origin, so it also covers the case where the support is empty. The map of special fibres sends
the origin to the target origin. This is the use of Laumon's Lemme (2.5.3.2), printed
pp. 166–167, in the tame case of Laumon 1987, (2.5.3.1).
