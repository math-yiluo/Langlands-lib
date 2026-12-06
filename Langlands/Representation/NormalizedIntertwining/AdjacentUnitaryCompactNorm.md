# Compact pairing of regular adjacent values

Let \(\sigma\) exchange two adjacent blocks. The tensor reindexing carries
the source tensor to the tensor for the permuted blocks. The definition
`permutedTensorCoreComap` pulls the target inner product back along this
linear equivalence.

`adjacentValue_comp_eval` takes irreducible admissible blocks over a \(p\)-adic
field and forward and reverse normalized presentations for the same
self-dual field measure. It assumes the cleared adjacent inverse identity
and existence of unnormalized presentations. For \(\sigma^2=1\), the
identity integral is regular everywhere and acts by the identity. Its
normalization uses the empty inversion set. If the forward presentation
is regular at \(s\) and the reverse presentation is regular at \(\sigma s\),
division by the denominators gives the composite of the two values. Its
evaluations agree with those of the original section after reindexing the
tensor factors by \(\sigma^2\).

`adjacentValue_compact_self_inner` also assumes the normalized adjoint
identity in the form of `AdjointStatement`. Each irreducible admissible
block carries an invariant positive Hermitian form \(h_k\). The target
core \(b\) pairs pure tensors \(v\) and \(w\) by the product of
\(h_{\sigma^{-1}k}(v_k,w_k)\) over the permuted blocks. The source core
is the pullback of \(b\). When every coordinate of \(s\) is purely
imaginary, the adjoint parameter \(-\bar s\) equals \(s\). The theorem
applies the adjoint identity with the forward image of the section as
the second section. The reverse value applied to this image is the
composite computed above. The two tensor reindexings compose to
reindexing by \(\sigma^2\), so the inverse of the second reindexing
leaves the first reindexing on the source section. This gives equality
of the integrated self-pairings with respect to the same Haar measure
on \(K\).

The compact integral uses the product form in the Library's
`AdjointStatement`. The adjoint parameter comes from Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.1 (4), printed pp. 607–608. The
algebraic argument uses the adjacent case of the composition relation
in §I.1 (1).
