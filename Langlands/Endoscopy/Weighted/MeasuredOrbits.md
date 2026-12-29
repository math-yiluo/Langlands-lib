# Products of measured chamber orbits

For chamber cells $A$, a category $C$ and scalar $d$, `MeasuredOrbits` equips the representatives of `OrbitCells` with the formula
$$
    \frac{d}{|\operatorname{End}(r_{c,j})|}=A.\operatorname{mass}(c,j).
$$
In a groupoid these are automorphism orders. By `OrbitCells.single` the same formula says that the full groupoid over each label has cardinality $m_{c,j}$ with $m_{c,j}d=A.\operatorname{mass}(c,j)$. `ofFibreMass` and `fibre_mass` convert in both directions. In particular, if $n=bq^r d$, `normalized` yields $n m_{c,j}=bq^r A.\operatorname{mass}(c,j)$, the normalization used for the untruncated masses in `PresentedTwistMass` when $n$ is the neutral order.

The single point block of mass $z$ is represented by the discrete category on one element with scalar $z$. The operation `product` combines representatives componentwise, pairing the classes and the cells separately as in `ChamberCells.product`. Coverage and separation hold in each coordinate. The endomorphism cardinal is the product of the two cardinals. For the second factor with `SFinite` measures (countable sums of finite measures), the product measure of a rectangular cell is the product of its measures. The sampled densities also multiply, giving scalar $dd'$ for the product.

`restrict` and `based` retain all cell measures and sample densities, since they change only the height functions. `map` carries measured orbits along an equivalence of categories. The inverse functor and counit give coverage. Full faithfulness gives separation and the same endomorphism cardinal.

For a standard local Lie family, suppose the twist partition and orbital models of `LocalLieFamily.orbitalCells` are given, with nonzero common kernel volume $V$. If $\chi(c)D=Vd$ for all classes, where $D$ is the half-discriminant, the mass identity in that theorem cancels by $V$ to give `LocalLieFamily.measuredOrbits` with scalar $d$. Its representatives still have the prescribed twisting elements. In particular the positive normalization of `positiveOrbitalCells` can be used directly with `ofFibreMass`.
