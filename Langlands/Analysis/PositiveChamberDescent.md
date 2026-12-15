# Descent in a positive chamber

`chamberPoints` pairs a parameter $a$ in a commutative group with a point $y$ of a group mapping to $j(a)k$ for $k$ in a given right factor. All coordinates $u_i(a)$ must be nonnegative. This models a positive torus, a covering group and compact right factors without choosing a section of the cover.

`hasRayDescent_chamberPoints` assumes finitely many additive coordinates, a positive multiplicative normalizer and rays that increase one coordinate by at least one while fixing the others. Each direction has a chosen lift and a model for the original function. The error of the model for a largest coordinate is assumed bounded on chamber points for each compact right factor. Then `HasRayDescent` holds with height the sum of coordinates.

For fixed length, a sufficiently large sum gives a largest coordinate large enough for every backward shift along its ray. Shifting both the lift and the parameter gives earlier points with the same right factor, and the coordinate sum decreases by a bounded amount of at least one. Multiplicativity factors the normalizer on the resulting segment. To estimate the errors, represent the same shifted lifts using the original parameter, for which the chosen coordinate remains maximal. Commutativity of the projected torus puts the finitely many shifts into an enlarged compact right factor. This argument does not require the lifts to commute.

`chamberPoints_ray_error` uses continuity of the projection to obtain a bound along translates of a compact subset of the covering group itself. On each generating ray the corresponding coordinate is always maximal.
