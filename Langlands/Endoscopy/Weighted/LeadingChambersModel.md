# Common root lists for faces and descent sections

`ChamberEmbedding` contains the Euclidean input to the rational chamber comparison of `LeadingChambers`. The data include a linear isometric embedding $f$ of the fixed apartment of the centralizer into the fixed ambient apartment. It fixes the flat $b$ of $S$ in the sense of `FixesFlat`. Every nonzero root vector of the centralizer has a label among the ambient roots, meaning that its linear form agrees with the label pulled back along $f$.

`ChamberEmbedding.ofWeyl` constructs these data from the two root set hypotheses, invariance of the ambient metric, the transport restriction and Levi twist, and a Levi–Weyl element with the two properties of `LeviWeylEmbeddingStatement`. The isometry and fixed flat come from `LeadingChambersWeyl`. The Weyl transform of an absolute root gives a label by `inner_rootVector_weylEmbedding`. A nonzero restricted root cannot have a zero label, as seen by pairing with the root itself.

## Signs and sections

For an ambient set of positive roots $Q$, `partnerRoots` takes the roots of the centralizer with a label in $Q$. This operation is monotone. At a point $f(y)$ it gives precisely the positive roots at $y$ by the covering property. On $b$ every point has such a representative with the identical underlying cocharacter. The embedded partner roots therefore give the positive set for the actual embedded root system.

Choose a representative in $b$ for each ambient face, and a default point in $b$ for any other index. The zero and nonnegative absolute roots give `ambientLevi` and `ambientRoots`. As in `LeadingFan.ofEmbedding`, choose a transverse offset $\xi$ for the Levi roots of the embedded centralizer face. The padded flat $A$ is the sum of the image of the centralizer Levi flat and the perpendicular complement of the image of the entire apartment.

In `descentSection` the chosen intersection point $p$, if it exists, satisfies $p-\xi\in b$. Both $b$ and $\xi$ lie in $A$, so $p=f(y)+z$ with $y$ in the centralizer Levi flat and $z$ perpendicular to the embedded apartment. All embedded Levi roots kill $z$. If the intersection is empty, $y=0$ gives the required empty positive set. Thus `exists_section_point` gives the signs at an image point for every index without a nonvanishing assumption on the coefficient.

`ChamberEmbedding.fan` applies `LeadingFan.ofEmbedding` with all ambient labels and the refinement lists of `faceLevi` and `faceRoots` at this representative. The lists are computed inside the intersections of the ambient lists with $T$. The new Levi list is contained in the old Levi list and the new parabolic list in the old parabolic list, since every zero pairing is nonnegative. The construction uses only the shared transports, root sets and embedding.
