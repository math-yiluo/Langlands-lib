# The individual terms in a stable period row

James Arthur, *A stable trace formula II. Global descent formulas*, §2, pp. 26–28, groups the plain stable expansion by the images of rational stable classes and then sums over central translations. Here the row is the one in `StableSum.PlainOrbits.Test`. Its inner index is the pair of a bounded geometric class and a plain unipotent label in the selected orbit.

For an outer class with nonzero indicator, `Section` chooses a translating unit for each bounded geometric class. `section_nonempty` uses the bounded lift in the test data, semisimplicity through the quotient and connectedness of the centralizer when the derived group is simply connected. The resulting surjection from units need not be injective.

`Section.value` multiplies the quotient weight, the plain descendant coefficient and the weighted test value at the translated argument. Summing over the finite unipotent labels recovers the original expansion there. The translation rule for the weighted integrand then identifies this sum with the contribution of the chosen geometric class, independently of its translating unit. `Section.row_eq` keeps this finite sum inside the series over geometric classes.

`Section.row_of_embedding` derives a finite regrouping rule. Assume that a finite set of labels embeds in the pairs above, its image contains the support of the individual entries at the given argument, and the weighted values match there. The support condition makes the family on the product summable. Its sum equals the iterated sum by the product summation theorem, and restriction to the embedding followed by finite summation gives the desired row. This argument does not infer summability of individual entries from summability of their sums over unipotent labels.
