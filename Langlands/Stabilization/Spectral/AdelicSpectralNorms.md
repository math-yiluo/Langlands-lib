# The two archimedean bounds

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.3(ii)–(iii), p. 1207, use a bound on the real part of an
infinitesimal character and a cutoff on its imaginary part.
`AdelicTwist.IsSpectralNormPair` specifies how to read both sizes from
the central algebra character used by `CanonicalSelection`.

Fix a split Cartan subalgebra \(H\) of the complexified Lie algebra of
\(G(F_\infty)\). Use a complex basis \((b_i)_{i=1}^n\) of \(H\)
with the following additional property. In the coordinates supplied by
`InfiniteAdelicGroupPoints.complexifiedTangentCoordinates`, every component
of every \(b_i\) is the differential of an algebraic cocharacter evaluated
at \(1\) in the Lie algebra of the multiplicative group. There are two
complexified factors at a complex place. This prescribes real directions
even on central summands, where roots alone cannot determine them.

Use one invertible real linear map \(S\) of \(\mathbb R^n\) to specify
the metric on the dual coordinates. For each infinitesimal character
\(\nu\) require at least one Harish-Chandra representative \(\Lambda\)
on \(H\). The predicate `RealReductive.IsHarishChandraParameter` uses
the shifted Verma congruence with weight \(\Lambda+\rho_X\).
For **every** such representative the two functions have to give
\[
  \left\|S\big((\operatorname{Re}\Lambda(b_i))_i\big)\right\|_2,
  \qquad
  \left\|S\big((\operatorname{Im}\Lambda(b_i))_i\big)\right\|_2,
\]
respectively. The representative independence is thus a condition on
the data. `AdelicSpectralNorms` packages functions satisfying it. The
definition does not assert their existence or fix a particular scale for
the metric.
