# Equivariance at singular parameters

`RegularOnFlat` asks a family of linear maps between induced spaces to have a finite expansion on every flat input, with coefficients analytic at the specified parameter and flat output sections. `RegularTranslations` requires this of each right action at every parameter. These conditions are used when passing from a maximal step to a family on the full parameter space in the reduction of AGIKMS §§2.1–2.3. A compact restriction can determine a linear extension before one knows that it is equivariant.

For any linear test of the restriction to $K$, flat outputs give constant vectors. The finite expansion thus gives analyticity of the tested map. `RegularOnFlat.test_comp` expands the inner map first, then applies the same observation to each of the finitely many resulting inputs of the outer map.

Suppose the linear family agrees with a family of intertwiners frequently at a parameter. Test both orders of composition with the right action of a fixed group element on a flat extension of an arbitrary section. Both tests are continuous. Frequent equality gives equality at the parameter, and separation by linear tests and injectivity of compact restriction give the intertwining relation. This uses flat extensions for the source and the Iwasawa decomposition for the target.

`RegularEntry.of_linear` applies this argument at every point of a neighborhood contained in the closure of the set of agreement. It takes the given linear map wherever it intertwines and zero elsewhere. This preserves the expansion at the center and the original agreement on an open set dense near the center. Each input may have its own expansion neighborhood.
