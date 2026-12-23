# Determining elliptic integrals from split profiles

For a two-dimensional real block, the split upper-entry integral of a radial
profile \(f\) has the form
\[
  A f(t)=\int_{\mathbb R} f(w^2+t)\,dw .
\]
This motivates the auxiliary definition `profileAbel`. The comparison uses
continuous complex-valued profiles that vanish for all sufficiently large
positive arguments. Their values at negative arguments are immaterial for
the split parameters \(t\ge 0\).

`profileAbel_twice` identifies \(A^2 f(t)\) with
\(\pi\int_t^\infty f(u)\,du\). The integrand on the plane is continuous
and compactly supported. Fubini in the two real coordinates of the complex
plane gives the iterated transform. Radial integration followed by
\(u=r^2+t\) gives the tail integral with the indicated factor.
Consequently, equality of transforms for nonnegative \(t\) gives equality
of all integrals from zero to \(t\). Differentiation at positive endpoints
and continuity at zero prove `profileAbel_injective`.

For the half-angle transfer of `KPArchHalfAngle`, suppose the integral of
`halfProfile g t` agrees with \(A f(t-2)\) for all \(t\ge 2\).
`halfProfile_split` evaluates the former as \(A g(t-2)\).
Thus `eqOn_of_halfProfile_split` identifies \(g\) with \(f\) on the
closed positive half-line. For \(s^2\le 4\), `halfProfile_elliptic_of_split`
then gives
\[
 \int_{\sqrt{4-(s^2-2)^2}}^\infty
     \operatorname{halfProfile}(g,s^2-2,w)\,dw
   =\int_{\sqrt{4-s^2}}^\infty f(u^2+s^2-4)\,du .
\]
Indeed `halfProfile_elliptic` first gives the right side with \(g\), and
the lower limit ensures that all arguments are nonnegative.
