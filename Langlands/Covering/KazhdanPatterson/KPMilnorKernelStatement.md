# The higher-rank type A Matsumoto input for Kazhdan–Patterson covers

`KPMilnorKernelStatement` specializes Matsumoto's Corollary 5.11 to the
standard type A Steinberg presentation of \(\mathrm{SL}_{m+1}(F)\) of
rank \(m\geq2\), written \(m=r+2\) in Lean, with \(F\) infinite. The kernel of the actual transvection
projection is central. A multiplicative equivalence from
\(K_2^M(F)\) to that kernel takes the symbol \(\{a,b\}\) to the
Steinberg torus defect \(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\)
at every simple root in the standard coordinates. All these roots
have the same length. The rank-one symplectic symbol presentation
is `TypeARankOneMatsumotoKernelStatement`.

The consequence
`typeATorusQuotientProjection_injective_of_milnorKernel` concerns the
actual quotient of the presentation by the torus defects. The image
there of every pure-tensor Milnor symbol is one, since its image in
the Steinberg projection kernel is a torus defect. Tensor induction
then makes the whole image of the Milnor group trivial. Thus an
element mapping to the identity in the special linear group has
trivial image in the torus quotient. This gives the injectivity
needed when the adelic lift descends through the rational kernel.

## Source

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes
semi-simples déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), §5,
pp. 22–23 (PDF pp. 23–24) for the universal extension and pp. 25–26,
29–31 (PDF pp. 26–27, 30–32) for the defect orientation, equal-length
comparison, Theorem 5.10 and Corollary 5.11.
[DOI 10.24033/asens.1174](https://doi.org/10.24033/asens.1174)
