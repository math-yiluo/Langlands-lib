# The target lift at an integral Jordan representative

`DiagramLevi.TargetChart` records the rational group identification on the endoscopic side, compatibility of `DiagramLevi.target` with left translation, and the inclusion of the integral model's points in the level of the lift. These are extra coordinate hypotheses. The target lies in a central twist, so the quotient of any two rational geometric coordinates is Galois fixed. Descent of this quotient realizes any such coordinate in the chart given a base point. Freeness of rational translation gives injectivity using the embedding into geometric points.

The lemma `integral` compares two points whose geometric coordinates are units over the unramified extension. Their rational quotient belongs to the hyperspecial subgroup by `DiagramTorsionCoordinate.mem_integralPoints_iff`. Thus their lifts agree.

For the exponential displacement in `DiagramExponentialProduct`, the logarithm and nilpotence tests map along the homomorphism from the logarithm's group through the connected centralizer to the endoscopic group. Under the group bound and `KillsCover`, triviality of the pulled-back character on the hyperspecial subgroup and the simply connected derived cover gives `exponential` by `CoverDifferential.character_exponential`.

In `representative`, the torsion part of `IntegralRepresentative` satisfies the central rationality equation. Realize it in the chart and translate it by the preceding displacement. The Jordan product and injectivity identify the result with the specified conjugate. Its lift therefore equals the lift at any integral origin. This is a reduction for the hyperspecial comparison in Waldspurger §5.4. It concerns the conjugate itself and leaves the change by the geometric conjugator separate.
