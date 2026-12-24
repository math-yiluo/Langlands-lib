# Real rotations and geometric conjugacy of Cartan values

`EllipticPlanes.GeometricSOConjugate` asks for complex extensions of two real orthogonal elements and a determinant-one complex orthogonal isometry conjugating the first extension to the second. The extensions agree with the given linear maps on real vectors. Uniqueness in `ExtendsReal.eq` permits computing this relation with any specified extensions.

Let $F$ be a frame on a compact Cartan with `IsConnectedRealPoints`, and let $e$ be a real signed plane chart of matching even degree. The continuous homomorphism `Frame.realRotation` takes a Cartan element to its unitary coordinates by `Frame.toTorus`, orders them by `chamberOrder`, and applies `Chart.embed` to form a real special orthogonal element. `ComplexChart.rotate_real` identifies its extension with `chartRotation` of the frame values for every complex chart above $e$.

For a connected Cartan, a positive system and a regular source element $t$, `Frame.geometric_iff` gives

$$
 R_e(t)\sim_{\mathrm{SO}(\mathbf C)}R_e(t')
 \quad\Longleftrightarrow\quad
 \exists p,\quad \operatorname{flips}(p)=1,\quad F(t)=\operatorname{act}(p,F(t')).
$$

Here $F(t)$ denotes the coordinate list. More generally the second chart can be $f$ provided its complex torus embedding is conjugate to the first by a special orthogonal isometry preserving the marking (`ComplexChart.Stable`). Composing with this isometry or its inverse reduces the comparison to a single chart. Now `Frame.denominator_values_ne` supplies the hypothesis of `soConjugate_chartRotation_iff`. For one real chart, `realEllipticComplexification` provides the common complex chart.

Under linear independence of the frame forms and matching discrete orthogonal data, `Frame.classSum_eq_of_geometric` and `Frame.classSum_eq_of_stable_charts` apply `Frame.classSum_eq_of_act` to two regular points. The sums of class characters over `OrientedClasses`, with coefficient one on each class, agree. The group carrying these characters is the one of the given frame. The geometric hypothesis concerns the images under the specified rotation homomorphisms. The construction neither assumes those homomorphisms injective nor identifies the family of classes with a Langlands packet.
