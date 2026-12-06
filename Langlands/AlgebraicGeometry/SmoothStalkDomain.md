# Domains on the smooth locus over a field

`isDomain_stalk_of_mem_smoothLocus` proves that a stalk at a smooth
point of a scheme locally of finite presentation over a field is a domain.

A smooth affine chart near the point becomes étale over a polynomial ring
after a further localization. The polynomial ring is integrally closed in
its fraction field. The desired stalk is a localization at a prime of the
étale algebra.

The proof tensors that localization with the fraction field of the
polynomial ring. The tensor product is a reduced Artinian algebra over the
fraction field and hence a product of fields. Smooth base change and
localization commute with integral closure, so each idempotent of this
product comes from the original local ring. Flatness makes the map to the
product injective. For any zero product, the idempotent supported on the
nonzero coordinates of the first factor fixes that factor and annihilates
the second. The lifted idempotent in the local ring is zero or one, which
forces either the first or the second factor to vanish.
