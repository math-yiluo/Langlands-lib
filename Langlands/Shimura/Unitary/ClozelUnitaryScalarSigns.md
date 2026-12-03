# The scalar signs in the unitary adelic group

The scalar torus of the similitude group has square multiplier. Its intersection with the multiplier-one group therefore consists of square-one scalars. This is the group \(M\) of Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, §5.2, (5.14), printed pp. 136–137.

For each rational coefficient algebra, `clozelUnitaryScalarSignPoints` constructs the map on square-one units by passing from the multiplicative group to the represented scalar torus and lifting through the represented multiplier kernel. Its adelic specialization `clozelUnitaryScalarSigns` is continuous, has central image, and carries principal signs into the principal unitary subgroup. Every equality between a scalar adelic point and an included unitary point arises from these signs.

`clozelScalarAdelicEquiv` identifies the actual scalar adelic points with rational ideles and the rational scalar points with principal ideles. Pullback along this identification sends a Hecke character to a continuous character of the scalar points trivial on rational scalars.
