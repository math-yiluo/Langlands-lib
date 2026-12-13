# Products of block point models

`BlockPointModel.IsPointProduct` requires the projections to give a bijection on points of every test scheme. A finite product isomorphism gives such projections after reindexing. For a morphism between two such families which commutes with the projections, `IsPointProduct.mem_range` proves the range condition factor by factor. The reverse implication chooses preimages in all factors and lifts them through the source product. Injectivity for the target product proves the required equality.

`BlockPointModel.product` assembles single-multiplier models of common matrix size into a model with a matrix and multiplier for each index. Matrix support may depend on the index. Evaluating a unit and its inverse in each factor gives the support hypotheses for lifting in each model. The product bijection combines those lifts and also yields faithfulness. Naturality follows from the factor coordinate formulas.

The diagonal, triangular and unitriangular tests follow from the range criterion. For the last test the ambient projections of the triangular point must also agree with the triangular inclusions in the factors. The multiplier condition then says precisely that every component equals one.
