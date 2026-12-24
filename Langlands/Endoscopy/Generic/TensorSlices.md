# Isolating regular slices for the endoscopic product

`TensorSlicesStatement` supplies the product version of the regular
slice calculation for the comparison of AGIKMS, arXiv:2410.13504v3,
Appendix D.3, pp. 183–184.

Let two second countable locally compact Hausdorff groups with
bi-invariant Haar measures act continuously on locally compact totally
disconnected Hausdorff spaces $Y,Z$, with the given product action
componentwise. For any two finite orbital rows $A,B$ there is a row
$T$ for the product measure satisfying `TensorRow A B T`. This means
that the indices of $T$ correspond bijectively to pairs of indices of
$A,B$ and each corresponding triple satisfies `TensorTerm`. Thus each
term has the product point, weight, integral distribution and quotient
volumes on rectangles.

Every such $T$ has value the tensor product of the two weighted row
distributions. Suppose moreover that $Y,Z$ are modules over the same
nonarchimedean local field with their module topologies. Give each
factor a character germ with finitely many regular terms. If the rows
have `RegularSlices` for these germs at a common scale $s$ with factors
$Δ$ and $Δ'$, then $T$ has `RegularSlices` for `tensorGermData` at $s$
with factor $(r,t) ↦ Δ(r)Δ'(t)$. The regular dimension in this conclusion
is the sum of the two regular dimensions.
