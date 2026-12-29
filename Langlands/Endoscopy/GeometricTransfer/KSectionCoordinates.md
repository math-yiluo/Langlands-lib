# Dual cochain and point relative to a source homomorphism

`NormalizingSection.Represents` records two torus coordinates in the comparison of sections underlying Mœglin–Waldspurger I.2.2, pp. 31–32. Write $u$ for the dual torus map, $c$ for the endoscopic section, $s$ for the twisted element, and $\vartheta$ for the matrix twist. For a fixed source homomorphism $n$, the coordinates $(\lambda,z)$ are specified by

$$ n(w)=u(\lambda(w))c(w),\qquad s=u(z)\vartheta. $$

When $u$ is injective these coordinates are unique. The homomorphism laws for the two sections give the cocycle law for $\lambda$ by cancellation. If $n(w)$ commutes with $\vartheta$, expansion of $s n(w)$ in the two orders gives

$$ u\left(\frac{z\lambda(w)}{\widehat\theta(\lambda(w))w(z)}\right)=a_E(w), $$

where $a_E$ is the datum's central cocycle. `Represents.cycle` assumes that torus preimages of these central values map trivially to the dual of the cover, that the relation map is the twisting difference, and that the integral coordinates of $\lambda$ are continuous. Applying the cover map to this identity yields the differential equation for the projected pair, completing the proof that it is a Weil cycle.

`Represents.varied` keeps $n$ fixed and divides the coordinates by the angular cocycle and sign of `KAngularProjection` when the datum and section are those of `KChangedDatum`. The point calculation uses that a sign is self-inverse. Uniqueness and `Difference.project_div` then give `project_varied` for any representatives in these coordinates. The existence of such sections and the identification of these coordinates with those of a particular diagram are separate hypotheses.
