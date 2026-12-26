# Relative height coordinates for imaginary twists

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.6, pp. 197–198, describe the heights as torsors and use
the map defined by weighted characters. For the twisted trace and
weighted character coefficients see Waldspurger, *La formule des
traces locale tordue*, arXiv:1205.1100v2, §6.4 (4) and (6),
pp. 132–134.

Let $j:\tilde Y\to\tilde X$ be the Levi embedding, $z$ the image
of the chosen Levi origin and $h_z=\tilde H_X(z)$. Write $e$ for
the coordinates of `LeviSpectrum` and $e_X$ for the ambient frame.
`relativeChart` and `relativeProjection` are respectively

$$
 C_z(g)=e_X(\tilde H_X(g))-e_X(h_z),
 \qquad p(x)=e_X\bigl(H_{\rm lin}(e^{-1}x)\bigr).
$$

Here $H_{\rm lin}$ is `leviHeightLinear` on the images of twisted
logarithmic heights. The subtraction makes the projection on the
two coordinate lattices additive. Return to the original ambient
height by $u\mapsto e_X^{-1}u+h_z$.

`RealizesTraces` identifies the trace on each compact orbital class
with `imaginaryTrace` on its representatives. The representations
come from `PadicTraceBound.Unitary`, with the original twisted
intertwiner, the character of the source and its Haar measure.
The twist multiplies the acting representation by the phase of the
linear height and the intertwiner by the phase of the Levi chart
origin. The latter origin is zero in the chosen Levi coordinates.
The coefficient convention is integration against the negative phase
with probability Haar measure on the Levi imaginary torus.
