# Semisimple matrix coordinates of split local points

`HasSemisimpleGeometricCoordinates` means that every matrix coordinate of a geometric
point acts semisimply on column vectors. Geometric conjugation sends each matrix
coordinate to a similar matrix, since evaluating the geometric chart on one coordinate
maps the conjugating unit to an invertible matrix. Combining a given conjugator with
the diagonalizing element supplied by `IsSemisimple` therefore gives semisimplicity of
all the geometric coordinates.

For a base point in the stable class of a semisimple point, each upper-place coordinate
is semisimple over its own coefficient field. The geometric coordinate above that
place is the image of the base matrix under the place embedding. The squarefree
minimal polynomial criterion over the local field descends its semisimplicity.
