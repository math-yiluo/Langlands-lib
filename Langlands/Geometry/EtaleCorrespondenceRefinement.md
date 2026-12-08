# Fixed points under a torsor refinement of a correspondence

Let \(c_1,c_2:C\to X\) be the legs of a correspondence, \(s:X\to T\) a
structure map, and \(F:X\to X\) an endomorphism. The type
`AgreementPoints s c₁ c₂ F` consists of morphisms \(y:T\to C\) satisfying
\(s\circ c_1\circ y=\operatorname{id}_T\) and
\(c_1\circ y=F\circ c_2\circ y\). This gives the fixed geometric points
of a Frobenius-twisted correspondence when \(T\) is the spectrum of the
algebraic closure of the residue field and \(F\) is the geometric-fibre
Frobenius map.

For a refinement \(\pi:C'\to C\), each leg is precomposed with \(\pi\).
`projectAgreementPoint` sends a refined point to its image in \(C\).
The two defining equations at a refined point are the equations at its
image by associativity of composition. The equivalence
`agreementPointsEquiv` therefore identifies the refined points with
pairs of an original point and a lift of that point along \(\pi\).

Suppose \(T=\operatorname{Spec}\Omega\) for an algebraically closed field
and \(\pi\) is a finite geometric torsor with deck group \(\Gamma\).
`torsorFibreEquiv` chooses a lift of an \(\Omega\)-point along the
surjective finite étale morphism. Free transitivity identifies all of
its lifts with \(\Gamma\). The equivalence `torsorAgreementPointsEquiv`
uses this identification on every fibre to express the refined point
type as the product of the original point type and \(\Gamma\).

When the refined point type is finite, `sum_torsorAgreementPoints`
proves that a weight taken from the image point contributes once for
each deck element. The original point type is finite since it embeds
into the product using the identity element of \(\Gamma\). The proof
reindexes the sum through the product equivalence and evaluates the
constant sum over each deck group. In particular this counts the
multiplicity in a fixed-point sum when both Hecke legs factor through
a common level and the local weight is pulled back from that level.
