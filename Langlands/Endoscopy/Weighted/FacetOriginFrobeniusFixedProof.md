# Reductions of the full fixer are fixed by twisted Frobenius

The theorem `originFrobeniusFixed` proves `OriginFrobeniusFixedStatement`
of `FacetOriginReduction`. The key step is equivariance of reduction on
integral sections, proved in `Chart.OriginModel.reduce_conj_frobenius`.

## The comparison on integral sections

Let $H=C.\mathrm{point}(h)$ for the shifting torus point $h$. Choose a
Galois element $\sigma$ realizing the tame operator $\tau$ given by
arithmetic Frobenius with trivial inertia component. In the chart at the
origin the Galois action is corrected by
$a=H\sigma(H)^{-1}$, defined as `C.originCorrection h σ`. Write $r$ for
`M.reduce` and $\Phi$ for `Γ.twistedFrobeniusHom`, the composite of
arithmetic Frobenius with `Γ.twistPoints` in that order. If integral
sections $x,y$ with generic points $x_K,y_K$ satisfy
\[
 y_K=a\sigma(x_K)a^{-1},
\]
then $r(y)=\Phi(r(x))$.

The proof uses `reduce_of_isGaloisImage` from `FacetOriginGaloisComparison`.
Three facts give its hypotheses.

* `exists_isGaloisImage` gives an integral image $y$ for each $x$, using
  the realization of the transport, the position of the point and the shift.
* `adjoint_reduce_conj_frobenius` in `FacetOriginFrobeniusCoords` compares
  the adjoint actions of $r(y)$ and $\Phi(r(x))$. It uses compatibility of
  the model with reduction of Lie coordinates and the grading's Frobenius
  formula on those coordinates.
* `exists_isGaloisImage_torus` supplies related lifts of every torus point
  and its image under $\Phi$. The required formula on all characters is
  `hΓ.frobenius` from standardness, since the residue automorphism of
  $\tau$ is arithmetic Frobenius and the action of $\Phi$ on points is
  the defining formula of the twisted Frobenius.

In this comparison the adjoint calculation alone could leave a central
ambiguity. On the reduction kernel the corrected image reduces to an
element of $p$-power order in the adjoint kernel, hence to the identity.
The comparison theorem thus descends the corrected action through the
surjective reduction map, then uses agreement on the torus and in the
adjoint representation to identify the resulting homomorphism with $\Phi$.

## The fixed point

`WeightImage.exists_realizer` gives a lift $\sigma$ as above. For a rational
fixer point $g$, the assumed inclusion in `M.integral h` gives the section
used for `M.fixerReduction h hle g`. Its generic point is $HgH^{-1}$.
Rationality gives $\sigma(g)=g$, so
\[
 a\sigma(HgH^{-1})a^{-1}=HgH^{-1}.
\]
`exists_fixer_section_corrected` supplies this section together with its
reduction and the displayed equality. Applying equivariance with $x=y$
and reversing the equality gives $\Phi(r(x))=r(x)$ as required.
