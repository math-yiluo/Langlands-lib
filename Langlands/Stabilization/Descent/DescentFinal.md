# Counting rational contributions in the last descent sum

`DescentFinalStatement` isolates the passage from the right side of
VII.8.3(1) to the invariant coefficient of VII.1.9. The pair in the cover
determines the parameter \(X\) via the given equality of coordinate systems.
All coefficients use the same set \(V\) of places.

`Rational.fibre C` describes the part of the rational descent set mapping
to the global rational conjugacy class \(C\). The hypotheses give its
invariance under double classes and its nonemptiness precisely over the
label \(X\). They identify its intersection with the chosen representatives
using `label`, and its description at a representative using the conjugacy
chart. If \(X\) is outside the image of \(\chi\), every fibre is empty.
Here the ambient space `P.D.Y` only supplies coordinates. The hypothesis
that `R` represents all outside double classes is needed only for a
realized parameter.

`MeetsLevels` uses local twisted conjugacy into the specified levels
outside \(V\), as in VII.8.4(2). The equivalence with the outside condition
and the support implication for the global coefficient are inputs. The
first conclusion replaces the possibly infinite sum defining the invariant
distribution by the finite image of `label`. The second gives emptiness of
the representative set and vanishing of the invariant distribution in
the unrealized case.

For each representative the homomorphism `i` identifies the intermediate
rational group with the rational points in the geometric descent subgroup
inside the full centralizer. `Formula` assumes the evaluation of VI.2.3(7)
with the index of the image of the connected group in that centralizer.
The remaining conclusions give the individual weights in VII.8.4(3) and
the equality after summing and dividing by the order of the chamber
stabilizer. Thus the normalized local sum agrees with the invariant
evaluation whenever the comparison of VII.8.3(1) holds eventually. The
statement uses the component, chamber and conjugacy results as premises.
It does not construct the geometric charts, establish the input coefficient
formula, or identify the local sum with the endoscopic expansion.

Source: Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.8.3–8.4, pp. 919–922, referring to VI.2.3(7),
VII.1.9 and VII.5.5.
