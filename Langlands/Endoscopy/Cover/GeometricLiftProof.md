# Evaluating the geometric preimage and descending the lift

`geometricLift` proves [GeometricLiftStatement](GeometricLift.md), the semidirect presentation version of Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Lemma 2.3.2, Construction 2.3.3, Construction 2.7.1 and Remark 2.7.2, pp. 21–22 and 37–38.

Apply [`geometricPreimage`](GeometricPreimageProof.md) to get an algebraic action and a pullback torus $R$ for each second maximal torus $S$. The conjugation laws specialize to the base field and `TorusConjugation.continuous_action` supplies continuity. Together with `rationalFactorization` these give `borelPresentation`, hence the required presentation in the coordinates $C(k)\rtimes T(k)$ of the simply connected cover and the Borel torus.

The two coordinates of `GeometricPreimage.points` are $y(x)$ and $t(x)$. The twisted product law for $y$ gives multiplicativity into the semidirect product. The topology is the product topology and both coordinates are continuous by postcomposition on affine points. The defining pullback square gives the required formula for the projection to $G(k)$. Factorizing the image of any $s\in S(k)$ in $G(k)$ gives a pair in $C(k)\times T(k)$. The pullback lifts that pair and $s$ to $R(k)$, proving surjectivity of $r$. The open mapping theorem applies since $R(k)$ is locally compact and second countable and $S(k)$ is locally compact Hausdorff.

The diagonal $i(u)$ projects to $1$ under $r$ and has coordinates $(u^{-1},f(u))$ in the presentation, hence represents the inverse of the kernel inclusion at $u$. Conversely, for $r(x)=1$ the image of $y(x)^{-1}$ in $G(k)$ equals that of $t(x)$. The defining pullback for the preimage torus $U$ in $C$ gives $u\in U(k)$ with these two projections. The points $i(u)$ and $x$ agree in both product coordinates and in $S(k)$, so the pullback for $R$ gives $i(u)=x$.

`GeometricPreimage.realizes` combines these point identities, the three relations from [`preimageLattice`](PreimageLatticeProof.md) and the assumed ordinary naturality laws into `PreimageTorus`. Finally [`rationalLift`](RationalLiftProof.md) applies to the same admissible presentation. In particular the resulting `RationalLiftAt` accepts this very diagram, with the additional ordinary naturality for $f$.

## Sources

T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
