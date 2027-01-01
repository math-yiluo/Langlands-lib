# Orthogonal changes of complex root coordinates

`RootBases.ComplexRayBases` asks for one complex chart on each oriented
root ray. Its upper and lower images are the exponentials of the two ray
spaces, the upper map is a topological embedding, and its Weyl element
belongs to the maximal compact subgroup. The upper coordinate must realize
the exponential basis comparison `ComplexPlane`.

The condition is independent of the particular chart with these images
and compact Weyl element. Indeed `OppositeImages.of_ranges` gives a
real-linear change of upper parameter $q$. The rank one comparison on $i$
gives $q(i)=\pm i q(1)$. Expanding in the real basis $1,i$ gives either
$zq(1)$ or $\overline z q(1)$ for $q(z)$. By `OppositeImages.norm_one`
the two compact Weyl elements imply $|q(1)|=1$. Thus
`OppositeImages.complex_norm` proves that this change is orthogonal.
`ComplexPlane.isometry` transports the orthonormal basis, proving
`ComplexRayBases.upper` for any such chart. Turning the chart by its Weyl
element and negating the parameter gives the lower and signed upper
coordinates in `ComplexRayBases.both`.

For Cartan paired bases, `complexRayBases_of_positive` needs charts only
on the positive directions at the original pair. The group Cartan
involution sends the two exponential sets to the opposite ones and fixes
the compact Weyl representative. Its action carries the selected basis
exponentials onto the opposite set by `CartanPaired.basis_mem` in both
directions. Hence composing a positive chart with Cartan gives the
missing negative chart with the same orthonormal basis of $\mathbb C$.
