# Comparing a conjugated Galois action by reduction

Let $M$ be an origin model with split chart $S$, let $K$ be the separable
closure of the local field, and let $\sigma$ be an absolute Galois element.
For a geometric point $a$ of the generic group, `M.IsGaloisImage σ a x y`
says that, on $K$-points, the image of the integral section $y$ is
$a\sigma(x)a^{-1}$. This relation uses the comparison `sectionsEquiv` to
pass from sections of the generic base change to geometric points. It is
the graph of `galoisConjSections` restricted to integral sections, as
expressed by `isGaloisImage_iff`.

This construction is a consequence of the definitions in `FacetOriginModel`
and the reduction kernel estimate in `FacetOriginKernelPower`. Its purpose is
to test equivariance on the special fibre using the adjoint action and the
torus. In particular, the argument does not require a Galois action on the
integral model as a scheme.

## Comparison on sections

Assume each integral section $x$ has a related section $y$. The generic
point map is injective, so the section $y$ is unique. Multiplicativity on
generic points makes the resulting map `integralGalois` a homomorphism.
Suppose an endomorphism $\Phi$ of the split group on geometric points
satisfies two conditions, writing $r$ for `M.reduce`.

* For all related $x,y$, the adjoint actions of $r(y)$ and $\Phi(r(x))$ agree.
* Each point of the chart torus is $r(x)$ for some related pair with
  $r(y)=\Phi(r(x))$.

`reduce_of_isGaloisImage` proves $r(y)=\Phi(r(x))$ for every related pair.
If $r(x)=1$, then $r(y)$ acts trivially in the adjoint representation.
By `reduce_pow_eq_one_of_conj_galois` a power of the residue characteristic
kills $r(y)$, so `SplitChart.eq_one_of_adjoint_of_pow` gives $r(y)=1$.
Smoothness and the Henselian property of the valuation ring of $K$ make
$r$ surjective. The kernel inclusion thus allows `MonoidHom.liftOfSurjective`
to descend the composite of `integralGalois` with reduction to an
endomorphism of the special fibre on geometric points. The two hypotheses
now give precisely the comparisons needed by `SplitChart.hom_ext_of_adjoint`.

## Full fixer

Take $H$ to be the image of the shifting torus point and
$a=H\sigma(H)^{-1}$. Suppose conjugation by $H$ carries the full fixer
into the integral points. For a point $g$ of the fixer, the section used
in `fixerReduction` has generic point $HgH^{-1}$. Since $g$ is rational,
$\sigma(g)=g$, so this section is related to itself. Under the preceding
comparison hypotheses `fixerReduction_fixed_of_isGaloisImage` gives
fixedness of its reduction under $\Phi$.
