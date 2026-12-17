# Symmetric Jacquet restriction on finite twisted characters

The construction realizes the normalized Jacquet operation on the twisted character space of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2–C.3, for the symmetric Levi in $\mathrm{GL}_{d+m+d}(E)$ with $d>0$. The two outer groups are grouped together before the middle group. Their involution includes the exchange. The construction also covers $m=0$.

`jacquetTrace` evaluates the twisted trace of the actual normalized Jacquet module of a finite-length representation. `JacquetOperator` specifies a complex linear map on distributions by requiring this value on each irreducible admissible twisted character. Its defining equation only concerns irreducibles.

`JacquetOperator.ofSymmetric` constructs such a map. An ordinary equivalence induces an equivalence of normalized Jacquet modules, which remains an equivalence in the symmetric coordinates. If the original intertwining operators correspond with scalar $z$, surjectivity of the coinvariant projection reduces the same assertion on the Jacquet modules to the original one. Thus `jacquetTrace_scale` gives precisely the scalar compatibility needed by `Fixed.exists_linear`.

`JacquetOperator.eqOn` proves uniqueness on the finite twisted character span by linearity. `mapsTo` checks on each generator that the output belongs to the corresponding span on the Levi. This uses finite length and admissibility of the normalized Jacquet module and the stable series expansion of its twisted trace. No constraint is imposed on values off the input span.
