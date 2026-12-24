# The regular difference on a twisted Levi

Let $F$ be a nonarchimedean local field of characteristic zero. Use a
triplet `t : Weighted.LocalTriplet X` and `L : SourceLevi X M`, in the
rational coordinates of simultaneous transfer. `Twisted.chart M` uses
the image of the logarithm on the twist-invariant rational characters
and the discriminant-normalized orbital integrals of `Weighted.sourceChart`.
Its compact test quotient is definitionally `M.tests.Q`. The subset
`L.L.regular` consists of regular Levi points whose images are also
regular in the ambient twisted space.

For $p$ in this subset, let $e_p$ be the corresponding normalized Levi
orbital distribution and let $d$ be a family of stable geometric
distributions transferring to $e_p$. In measure coordinates,
`Twisted.TwistedRowsStatement` asserts existence of such a family and,
for **every** such family, the formula

$$
  \operatorname{regularRow}(f)(p)
  = \sum_i I_i^{\mathcal E}(d_i,f)
    -J_M^G(p,\omega,f)
    +\sum_{\tilde L\subsetneq\tilde G}
       I_M^L(e_p,\omega,\phi_L^G(f)).
$$

Here the last sum runs over intermediate twisted Levi spaces containing
the given Levi, including that Levi when proper. The left side is the
endoscopic minus ordinary invariant integral on the ambient quotient.
The first sum uses `Weighted.LeviTransfers.weighted` with its individual
central coefficients, stable rows and test transfers. The lower ordinary
rows act on almost compact classes.

`Geometry.raw` computes $J$ by `ParabolicHeights.semisimpleJ`. It uses the
ambient character, the square root of the discriminant, the neutral
centralizer quotient measure of the ambient source, and the hull volume
in the supplied relative Haar measure. The base parabolic is the one of
`L`. The equisingularity condition is explicit. The identity is valid for
the supplied parabolic coordinates and volume. Its usual interpretation
uses the full family of parabolics and the relative volume of
`TraceFormula.Local.Equisingular`.

The input `Weighted.ComparisonInputs` uses the ordinary construction of
MW II.1.6 and endoscopic construction of II.1.12 and II.1.15. This includes
the lower rows, the stable inputs and the kernel condition for descent.
`Geometry.Compatible` requires the geometric extension of $J$ in the
local weighted theory to agree with the equisingular integral at these
masses. `Weighted.SourceStabilityLaws` and `Weighted.LocalRowsLaws` supply
the regular support and compact representative criteria. This calculation
does not require the equality of the two invariant integrals.

The formula expands the left side of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VIII, Introduction (1), p. 933,
and VIII.4.4(1), p. 975, using vol. 1, II.1.1–2, pp. 184–186, II.1.6,
pp. 197–198, II.1.12, pp. 229–230, and II.1.15, pp. 257–258.
