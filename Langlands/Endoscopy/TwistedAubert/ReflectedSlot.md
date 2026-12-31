# Testing the opposite row

The pinned automorphism of the ambient general linear group carries a matrix inserted in a single Levi factor to the reflected factor of the reversed Levi. `twist_slot` specializes the pinned Levi embedding formula to a matrix supported in a single coordinate. On that coordinate it retains the rank identification explicitly. All other coordinates are the identity.

For a stable cut, `opposite` identifies the two row groups by rank transport followed by the pinned automorphism of the target row. `stable_slot` applies the intertwining identity of the stable Jacquet transport to the Levi section of the inserted matrix. The embedding formula identifies the transported section with the opposite section. Projecting both sections to the Levi gives the required identity for the operator on the Jacquet module. The identity is used to test overlaps in the geometric comparison of AGIKMS §4.3.
