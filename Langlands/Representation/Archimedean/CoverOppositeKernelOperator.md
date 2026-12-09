# The normalized split kernel as an operator

Use a finite central cover, a minimal parabolic pair, and the modular
opposite chart of `CoverOppositeVectorMass`. The covering group is locally
compact, Hausdorff and second-countable. The lifted contracting parabolic
is locally compact, and the chart, compact quotient and covering group
have their Borel measurable structures. The compact group carries Borel
Haar measure. The coefficient space is a complex Hilbert space.

The definition `inducedSmoothTranslateCompact` restricts the left translate
of a smooth induced section to the lifted compact group. The resulting
continuous compact section remains right Levi-covariant. Under the
supremum norm, `coverNormalizedSplitKernelOperator` represents the
normalized split kernel as a continuous linear map. Its norm bound comes
from the integral inequality for the product of the two section norms.

The kernel commutes with left compact translation by associativity. For
inversion-invariant compact Haar measure, the substitution \(r=xk^{-1}\)
rewrites it as the normalized integral of translates by \(r a_s\), with
scalar density \(r\mapsto\langle w,u(r)\rangle\), where \(a_s\) is the
lifted split element at time \(s\). This equality uses the left action on
induced sections. Right invariance of the measure and the covariance of
the translated section give right Levi covariance of the kernel output.

The split element acts on the induced section first. The resulting section
is then averaged over compact left translates with density
\(r\mapsto\langle w,u(r)\rangle\). This is the order in Bernstein–Krötz,
§12.1.5, equation (12.4), with a section coefficient as the compact density
in the vector-valued setting.
[*Smooth Fréchet globalizations of Harish-Chandra modules*](https://arxiv.org/abs/0812.1684)
