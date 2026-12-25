# Evaluating lifts of logarithmic germ tensors

The theorem `germEvaluation` proves `GermEvaluationStatement` of the module
`Langlands.Stabilization.Local.WeightedReal.GermEvaluation` for every finite set
$R$ of vectors in a finite-dimensional real inner product space $E$, every subspace
$a$ and every complex vector space $D$. The source is the paragraph introducing
$\zeta(H)$ in Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), V.6.2, printed p. 565, together with the observation at the
end of V.6.1 that multiplication by a logarithmic function preserves weak
vanishing. The coefficient space $D$ stays fixed throughout, including any measure
factors it contains.

Write $F$ for `logFunctions R a`, $F_0$ for `weakKernel R a`, $U$ for `regular R a`
and $q:F\to F/F_0$ for the quotient map, so that `toTensorGerm` is
$q\otimes 1_D$.

## Reduction to the product observation

The theorem `germEvaluation_of_logProduct` derives `GermEvaluationStatement R a D`
from the hypothesis `LogProductStatement R a`. The theorem `germEvaluation` then
supplies this hypothesis by the theorem `logProduct` of the module
`Langlands.Stabilization.Local.WeightedReal.LogGermsProof`. Nothing else from
that module is used.

## Surjectivity and the kernel

Right exactness of the algebraic tensor product over $\mathbb C$ gives both facts
about $q\otimes 1_D$ that are needed. Mathlib's `LinearMap.rTensor_surjective`
makes $q\otimes 1_D$ surjective, because $q$ is. Mathlib's `rTensor_mkQ`
identifies its kernel with the image of $F_0\otimes D$ under the inclusion
tensored with $1_D$. So if two lifts $z,z'$ have the same image, then
$z-z'$ is the image of some $w\in F_0\otimes D$.

## Tensors with weakly vanishing first factors

The simp lemma `evalLift_tmul` records that `evalLift` at $H\in U$ sends
$v\otimes d$ to $v(H)\,d$; it holds by definition.

The private lemma `evaluation_of_error` proves two facts about the image of a
tensor $w\in F_0\otimes D$, by induction on $w$ (pure tensors and sums):

1. the function $H\mapsto \operatorname{evalLift}_H(w)$ lies in
   `weakVectorErrors`;
2. for every complex linear map $L:D\to F$ there is an element $u$ of $F_0$
   whose underlying function is $H\mapsto L(\operatorname{evalLift}_H(w))(H)$.

For a pure tensor $v\otimes d$ with $v\in F_0$, the evaluation $H\mapsto v(H)d$
is one of the generators of `weakVectorErrors`. Linearity of $L$ gives
$L(v(H)d)(H)=v(H)\,L(d)(H)$, which is the value at $H$ of the product $v\cdot L(d)$
in the algebra $F$. The hypothesis `LogProductStatement R a`, applied to the
weakly vanishing function $v$ and the logarithmic function $L(d)$, shows that this
product lies in $F_0$. For a sum, the vector errors form a submodule, and the sum
of the two elements of $F_0$ given by the induction hypotheses has the required
function, by additivity of the inclusion, of evaluation and of $L$.

## Conclusion

Given $z,z'$ with the same image and $w$ as above, linearity of evaluation gives
$\operatorname{evalLift}_H(w)=\operatorname{evalLift}_H(z)-\operatorname{evalLift}_H(z')$
for every $H\in U$. The first fact of `evaluation_of_error` is then the vector
conclusion of `GermEvaluationStatement`. For a test $L$, the element $u$ of $F_0$
from the second fact is weakly vanishing by the definition of `weakKernel`, and
its function is
\[
 H\longmapsto L(\operatorname{evalLift}_H(z))(H)-L(\operatorname{evalLift}_H(z'))(H),
\]
by linearity of $L$ and of the inclusion of $F$ into functions on $U$. This is
the weak equivalence of the two functions in the statement.
