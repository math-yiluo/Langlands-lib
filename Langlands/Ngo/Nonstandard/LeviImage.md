# The codimension estimate from smaller affine section spaces

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 6.3.5 describes the complement of the pointed anisotropic locus by Levi images. Corollary 6.3.6 uses the dimension formula of Lemma 4.13.1 to bound the codimension in the generically regular base. This module proves the dimension estimate for affine polynomial presentations of such images. Identifying actual exceptional points with Levi images and establishing the two dimension formulas remain geometric inputs.

## Relations in affine coordinates

`LeviImage.Parametrized d x` allows a polynomial map from affine space over an algebraic extension of the ground field into the ambient affine space. The source has at least `d` fewer coordinates. Every polynomial relation of the map must vanish at `x`. For an actual image point this holds by `Parametrized.of_image`.

`coheight_of_relations` treats a map into any domain of bounded transcendence degree. The polynomial ring modulo the kernel embeds in the domain. Noether normalization identifies the quotient dimension with its transcendence degree, which the injection bounds. The height formula for the prime kernel now gives the desired lower bound, which persists for any prime containing it.

`Parametrized.bound` applies this argument to the parameter polynomial ring. The transcendence degree in the coefficient extension is zero, so the tower formula leaves just the number of variables. `codim` takes the infimum over a set of such points. The parametrization may vary with the point.

## The dimension difference

`root_gap` uses the involution on indices of an integral root datum. If a proper subset is stable under negation, its complement contains two distinct indices, any missing root and its opposite. `dimension_gap` takes the two dimension formulas multiplied by two, with common rank, genus and nonnegative degree. The common terms cancel, leaving a difference of twice the dimensions at least twice the degree. `Parametrized.of_subsystem` combines these facts for an image point. Only stability under negation and properness of the index subset are used.
