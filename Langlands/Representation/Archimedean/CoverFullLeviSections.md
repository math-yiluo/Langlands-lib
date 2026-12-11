# Smooth sections for the full parabolic of a covering Levi

The zero Levi \(M\) of a parabolic pair has zero split Lie component.
`zeroLeviFullParabolic` takes the split part and the regular element both to
be zero. Its zero Levi is \(M\), and its split and unipotent factors are
trivial. Thus `zeroLeviFullParabolicRep` restricts the given action on
\(\widetilde M\) through the inclusion of the full inducing subgroup.

`zeroLeviFullParabolic_section_apply` expresses a section as the orbit
\(m\mapsto \sigma(m^{-1})v\) of its value \(v\) at the identity.
`restrictSectionToFullLevi` sends an ambient normalized smooth section \(F\)
to \(m\mapsto F(gm)\). Ambient covariance at the zero split parameter and
the identity unipotent element gives the Levi covariance. The ambient
right derivatives along the included Levi Lie algebra give its
smoothness witness.

This is the full-parabolic specialization of normalized smooth induction.
The translated restriction is used in the induction-in-stages argument
of Bernstein–Krötz, *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, §11.3, proof of Theorem 11.5, p. 49.

Literature ID `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`.
SHA-256 `f5f2e79d87532c9ac46389d7eb1606e0301eac0ba7c7972ab628e278e091ca3e`.
