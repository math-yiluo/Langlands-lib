# All finite relations among regular orbital integrals

Let `X` be a `SourceSpace` over a characteristic zero nonarchimedean local
field, with coherent neutral centralizer measures. For the conjugation
convention $p\mapsto g^{-1}pg$, the normalized orbital form at the new
point is $\omega(g)^{-1}$ times the old one. This is the convention of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, I.2.1, p. 28 and I.2.4, pp. 34–35. The module derives an exact
criterion for comparing finite orbital rows as in I.4.12 (9), pp. 99–100.

`SourceSpace.interpolate` gives simultaneous values on a finite indexed
family of strongly regular rational points, assuming the same character
law on the assigned values. Repetitions are allowed. Restrict to indices
at which the full rational centralizer lies in the kernel of the character.
Take one representative per rational conjugacy class there and use
[orbital interpolation](OrbitalInterpolation.md) with the whole ambient
group as the support region. Properness follows from `semisimpleOrbitProper`
and nonvanishing of the discriminant from `Source.discriminant_ne_zero`.
Conjugacy gives all remaining values in those classes. At every discarded
index the stabilizer forces both the assigned and realized values to vanish.

`SourceSpace.orbitalForms` maps the [formal quotient](OrbitRelations.md)
to the algebraic dual of the Schwartz–Bruhat space. For injectivity, suppose
a finite row has nonzero class. Choose a linear functional detecting that
class. Its values on the individual point classes in the support satisfy
the character law. Interpolate these values and take a test representative.
The row evaluated on this test is the nonzero value of the detecting
functional. Thus `orbitClass_eq_iff` characterizes equality of finite
orbital forms by equality in the formal quotient. The argument makes no
claim about relations among infinite sums or distributions on the singular
locus.
