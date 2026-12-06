# Galois fixedness from an intermediate apartment

The criterion tests an apartment point over the splitting field by restricting
to the largest split subtorus over a normal intermediate field. Let `c` be a
character of the containing torus over the intermediate field, and let `a`
and `a'` be characters of the split subtorus. When `c` and its conjugate restrict
to `n • a` and `n • a'` for the same positive integer `n`, the condition
equates the value at `a` and a rational point over the intermediate field with
the value at `a'` and the conjugate rational point.

`towerRestriction_eval` compares the restricted values in the direct and iterated base changes. The torus isomorphism carries the direct inclusion to the base-changed intermediate inclusion, and the group isomorphism carries the direct rational extension to the iterated one.

`KPApartmentData.galoisFixed_of_intermediate_restriction` takes a point fixed over the intermediate field. Its conjugate over the ground field is also fixed over the intermediate field by normality. The character condition gives equality of the restricted families. Transport to the iterated base change identifies these with the usual torus and field restrictions. Injectivity of restriction on the intermediate fixed apartment then identifies the two points.

`KPApartmentData.galoisFixed_transport_of_intermediate_restriction` expresses the same criterion for points given in the iterated base change. Transport reflects fixedness over the intermediate field and preserves the restricted values.
