# Orbit sections at regular nilpotent matrices

`ClassicalSectionStatement` supplies local orbit data for the small cell
calculation in the generic packet argument of AGIKMS, Theorem D.1.2 and
Appendix D.3. It combines the long string criterion of `IsometrySection`
with the two regular commutator rank formulas.

Over a nonarchimedean local field of characteristic zero, consider the
following points of the indicated Lie algebras with the conjugation action.

| Group | Nilpotent matrix \(x\) | Rank over the base field |
| --- | --- | --- |
| `evenPoints m d` | \(x^{2m}\ne 0\) | \(2m(m+1)\) |
| `groupOf (UnitaryRegular.conjugation a) (n+1)` for nonsquare \(a\) | \(x^n\ne 0\) | \((n+1)n\) |

In either case \(z\mapsto xz-zx\) defines a Lie space endomorphism of
the stated rank. There is a map \(s\) from the Lie space into the group,
continuous at \(x\), with \(s(x)=1\). For all \(y\) sufficiently close to
\(x\) that lie in its orbit, \(s(y)\) conjugates \(x\) to \(y\).
