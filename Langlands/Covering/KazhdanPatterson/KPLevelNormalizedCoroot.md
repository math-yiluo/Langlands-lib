# Coroot lifts in level-normalized Steinberg covers

In a central cocycle extension of the local general linear group, the
power root word takes the \(n\)-th power of the section value at the
transvection with parameter \((n:F)^{-1}t\). The Weyl word uses the
parameters \(a,-a^{-1},a\) in alternating root positions, and the coroot
word multiplies the Weyl words at \(a\) and \(-1\). If \((n:F)\ne 0\),
these words project to the transvection with parameter \(t\), the signed
Weyl matrix at \(a\), and the coroot matrix at \(a\), respectively.
If \((n:F)=0\), the total inverse gives zero as the divided parameter
and all three words equal the identity.

For the determinant-twisted pullback of a level-normalized Steinberg
pushout, the map to the special-linear pushout is injective on the
determinant-one subgroup. The determinant twist is trivial there, and
the level cochain changes its coordinates back to those of the original
pushout. When \((n:F)\ne 0\) and \(u^n=1\) for every \(u\in A\), the
map sends the power root lifts to those of the embedded roots. Any two
lifts of the divided parameter differ by a central coefficient, whose
\(n\)-th power is one. Applying the map to the coroot word \(h\) and
using `typeASteinberg_map_defect_eq_rootCoroot` identifies the defect
\(h(a)h(b)h(ab)^{-1}\) with the central inclusion of
`ρ (typeASteinbergDefect α a b)`, where \(\alpha\) is the embedded
root `(i.castSucc, j.castSucc)`. This is
`kpLevelNormalizedCorootLift_defect`.
