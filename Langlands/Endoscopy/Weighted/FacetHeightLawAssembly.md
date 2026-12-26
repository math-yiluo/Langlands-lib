# Joint height laws from grade kernels

## The enclosing grade

`OuterMassStatement` isolates the third clause of `HeightLawStatement` in
`FacetHeightLaw`. Fix two inherited data sets over local fields with the
same finite residue field, based datum, transport \(t\), words, Levi roots
\(S\), base point \(v_0\) and Euclidean identification \(e\). Assume
`WaldspurgerGood N (ringChar k)` and that the character rank is at most \(N\).
For both \(t\) and the enclosing transport \(t_0\), assume invariance with
respect to \(e\) and the position conditions at \(v_0\) and \(v\). Take
full compacts at \(v\) over the same residual group in the two fields, and
likewise for the enclosing groups. Let \(j,j'\) be inclusions into the
respective enclosing compacts and \(J,J'\) parabolics with the same
root data \(T,q\).

For each rational depth \(d\), common height \(H\) and permutation
\(\sigma\) of the enclosing grade \(t_0.\mathrm{grade}(v,d)\), the
statement asks for equality of the normalized probabilities

\[
  \Pr_{x\in K_v}\bigl(H_J(x)=H,\ j(x)|_{\mathrm{gr}_d}=\sigma\bigr)
  =
  \Pr_{x'\in K'_v}\bigl(H_{J'}(x')=H,\ j'(x')|_{\mathrm{gr}_d}=\sigma\bigr).
\]

Here each height comparison uses that field's evaluation of \(H\).
`HeightLawStatement.outerMass` recovers this assertion by applying
`finiteGrade` to the two grades and taking the third clause. Isolating the
clause allows its use independently of the comparison of absolute volumes
and the existence of translations with common grade maps.

## Comparing finite sums

`Inherited.Parabolic.joint_eq_of_fibreLaw` is the common argument for the
two probability comparisons. Let \(\rho,\rho'\) be locally constant
homomorphisms from the compacts into a group with common image \(A\), and
let \(\pi\) be a homomorphism recording the part of the action of interest.
The image is finite by compactness. For each \(a\in A\) choose representatives
\(x_a,x'_a\). The kernels are open in the ambient groups because the
compacts are open and the maps are locally constant.

`CosetAverage.transversal` and `jointHeightMass_cosets` of `FacetHeightCosets`
give the joint probability for the translated height and the visible action as

\[
  \frac{1}{|A|}\sum_{a\in A}
    \mathbf 1_{\pi(a)=\sigma}\,
    \mathrm{fibreLaw}_J(\ker\rho,m x_a,H).
\]

The kernel here is viewed in the ambient rational points. Each term agrees
with its counterpart if the fibre laws agree on representatives having the
same image. This argument requires finiteness only of the actual image.

For `outerMass_of_inputs`, take the pair consisting of the permutation
family on **all** grades and the permutation on the chosen enclosing
grade. Local constancy follows from that of reduction and the enclosing
action. `InclusionImageStatement` identifies the two images. Use the
second projection for \(\pi\) and the identity for \(m\).
`KernelRefinementStatement` in each field replaces the joint kernel by
the grade kernel. The first coordinates of matching representatives agree,
so the representatives themselves are graded translations from \(v\) to
\(v\) with the same grade maps and central height zero.
`fibreLaw_eq_of_gradePerm` now applies the translation form of
`FibreLawStatement` via `fibreLawStatement_iff` of `FacetFibreLawReduction`.

## The other three clauses

* The identity inclusions give the action comparison by `outerMass_refl`.
* For the translated height, `CommonTranslationStatement` supplies lifts
  \(m,m'\) with common grade maps. `At.coset_iff` puts them in the original
  cosets \(nK_v,n'K'_v\). Left invariance in `heightMass_mul_of_mem`
  permits these replacements. The two images on all grades are both the
  image of the residual group by surjectivity of reduction. Use this
  action in the finite sum with trivial \(\pi\). `FibreLawStatement`
  compares the terms for \(m x_a,m' x'_a\).
* For volumes, `specialTameStatement` gives tame root values at \(v_0\).
  `TameDescentStatement` there supplies reductions onto a common residual
  group \(M\). At \(v\) the residual group \(Z\) and reductions are already
  given. Write \(a(X)\) for the size of the image of the residual group
  \(X\) acting on all grades, and \(s(z)=\sqrt{|t.\mathrm{grade}(z,0)|}\).
  `At.volume_mul_card` applies `fixer_volume_mul` of `FacetFixerImage`
  using `GradeKernelVolumeStatement` and `GradeKernelOpenStatement`. With
  `Compact.Full.reduction` and `Reduction.range_gradePerm` it gives
  \[
       \mathrm{vol}(K_v)\,a(M)\,s(v)=a(Z)\,s(v_0).
  \]
  Openness of the kernel and compactness of the base fixer give a
  nonzero image cardinality. The depth-zero grade is finite and contains
  zero, so \(s(v)>0\). Cancelling the common factors proves equality of
  the two volumes. This step imposes no denominator condition at \(v\).

`heightLaw_of_outerMass` combines the four clauses using any tame descent
compatibilities. `heightLaw_of_inputs` supplies the outer comparison by
`outerMass_of_inputs` and gets tame descent from `TameReductionStatement`
by `tameDescent_of_tameReduction`. These are conditional implications.
Their mathematical inputs and the scope of the comparison with
Waldspurger's formulas are described in `FacetHeightLawInputs`.
