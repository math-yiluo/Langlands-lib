# Proper semisimple indices from a common geometric torus at one place

Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 73–75, (6.1)–(6.2), uses the correspondence of semisimple parts to organize the proper terms. The following finiteness test is intended for the case of trivial ambient central data.

`CommonTorus` fixes two maximal torus embeddings of a single torus over the algebraic closure, one into each of two components. `Represents` requires a point of this torus whose images are conjugate to the specified points on the two sides. The class on the left is expressed in geometric points using the coefficient comparison `eps`. For a fixed right point, `classes` is the image on the left of its conjugacy fibre on the right. It is finite by `finite_torusFibre`. A point stably conjugate to a represented left point has geometric class in the same finite set.

`TorusComparison` specifies one place of the given finite set, one representative of the ordinary semisimple class, and fixed such embeddings for each datum and base component. It requires the local semisimple point in each proper row model to be represented in this comparison with the ordinary point. The embeddings are fixed across the rows for each datum and component. The torus element may vary. This is a compatibility hypothesis on the models and the chosen ordinary representative.

`local_image` uses the local stable match in the representative of a global lift to put its local geometric class in `classes`. By `ProperRow.finite_key`, this proves `TorusComparison.finite` assuming a bounded cover for the occurring global sections in each component. The construction of the compatible embeddings and of the bounded covers remains separate.
