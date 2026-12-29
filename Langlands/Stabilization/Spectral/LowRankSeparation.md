# Separation through relative semisimple rank one

`LowRankSeparationStatement` specializes the separation formula of
`CanonicalSeparation` to a standard parabolic family with at most one simple
relative root. Its origin is the grouping at fixed infinitesimal character and
Hecke data in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.1, pp. 1204–1206. Absolute summability is an additional
conclusion. The rank restriction comes from the analytic argument. The ambient
group needs the discrete trace estimate through rank one, and every proper
Levi has relative semisimple rank zero.

The first assertion gives `CanonicalDiscreteTraceClass` on the ambient group
and `ProperFamily.Separates` for every finite proper family with `ProperInputs`
and finite regular classes. This includes the selected compression and proper
orbit sum at height zero for each label. For an archimedean Cartan frame and
an outside level preserved by the twist on which the character is trivial,
the coefficients of an integrable restricted tensor sum absolutely over
invariant pairs of infinitesimal and away Hecke characters at each fixed
radius. The sum equals `atRadius` on the image of all pairs for every choice
of reference label for the proper terms.

The second assertion supplies a finite family, `ProperInputs` and a common
Iwasawa compact given the smooth dimension and ordinary height coordinates.
Separation holds for the ordinary datum and, via `SeparatesTwist`, for each
normalized datum induced by an algebraic automorphism with a continuous
character trivial on rational points. These families share the Levi groups,
parabolics and untwisted source actions. The final assertion gives simultaneous
ordinary and pinned twisted separation for $GL_2$ over every number field,
with smooth dimension four and an ordinary height coordinate in $\mathbb R$.
None of the three assertions assumes the canonical discrete trace estimates.
