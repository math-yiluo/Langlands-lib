# Rational Borel invariance of the Kazhdan–Patterson inducing sections

`kpEisensteinSectionsBorelInvariance` proves `KPEisensteinSectionsBorelInvariance` over number fields for the coefficient and field universes of the statement.

For an upper triangular rational matrix, the diagonal entries are units. Multiplication on the right by the inverse of that diagonal matrix leaves an upper unitriangular matrix. The proof multiplies the column blocks of the unitriangular matrix in decreasing column order. Each block belongs to the radical for the cut at its column. The product of its strictly upper part with the strictly upper part of the smaller-column product vanishes, so the resulting matrix has the prescribed entries.

For a section in `kpEisensteinSections`, the rational matrices whose lifts preserve it by left translation form a subgroup. The section's unipotent law and `UnipotentLiftFamily.lift_rational` put each rational block in that subgroup. The rational torus law puts the diagonal factor there as well. This gives invariance under the lifts of all rational Borel elements, which is the left law used in the Eisenstein sum of Kazhdan and Patterson. [Kazhdan and Patterson, *Metaplectic forms*, §II.1, pp. 108–109](https://www.numdam.org/article/PMIHES_1984__59__35_0.pdf#page=75).
