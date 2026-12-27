# Multiplication on real geometric and orbital distributions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.2.1, pp. 496–497, define the action of an affine character
\(\tilde\chi\) by multiplication on tests and by transposition on
distributions. Formula (8) asserts that
\(\tilde\chi\gamma\in D_{\mathrm{tr\text{-}orb}}\) for
\(\gamma\in D_{\mathrm{tr\text{-}orb}}\).
`RealMultiplierStatement` treats the action on the ambient geometric
space and the orbital case of (8). The part involving transfers from
proper endoscopic data is outside this statement.

Use the real twisted chart \(x^{-1}p\alpha(x)\). The statement allows
any smooth complex multiplier \(m\) constant on these orbits. In the
inner case an affine character has the form \(m(p)=c\chi(p)\) in the
chart. For \(\chi\circ\alpha=\chi\), in particular for an inner
automorphism by a real point, such a smooth multiplier satisfies this
invariance since the factors \(\chi(x)^{-1}\) and \(\chi(\alpha(x))\)
cancel.

`smoothTestMul` sends \(f\) to \(mf\). It induces a unique continuous
linear endomorphism \(T\) of `realArchOrbital`'s quotient satisfying
\[
 T[f]=[mf], \qquad O_p(Tq)=m(p)O_p(q)
\]
for the regular evaluations. The quotient uses `SourceData` with its
full stabilizer measures and the common kernel of the regular orbital
forms. The convergence premise is the Endoscopy statement
`Transfer.Archimedean.OrbitalStatement`. The transpose
\(\delta\mapsto\delta\circ T\) preserves every prescribed support
condition and `realGeom`, the continuous forms supported on finitely
many rational orbits.

For the orbital space of V.1.3, p. 474, let \(N(p)\) be a subgroup of
the twisted centralizer, allowing the neutral centralizer convention.
For all the compatible Haar and orbit measures in `OrbitalDatum` assume
integrability on compact tests. The forms `orbitalForm` use
\[
 O_t(f)=\int_{N(p)\backslash G(\mathbb R)}
      \omega(x) f(x^{-1}p\alpha(x))\,d\dot x,\qquad p=t.\mathrm{point},
\]
with the zero convention for a nontrivial restriction of \(\omega\) to
\(N(p)\). Then \(O_t(mf)=m(p)O_t(f)\), also at singular points. This
identity is unchanged by a fixed scalar normalization of each form.
Every continuous form on the quotient whose pullback belongs to their
span is geometric, and its transpose under \(T\) still pulls back to
that span. No descent or continuity of an arbitrary singular orbital
integral is assumed in that implication.
