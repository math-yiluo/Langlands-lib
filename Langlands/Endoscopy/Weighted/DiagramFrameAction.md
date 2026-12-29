# The action on a pair of pinned frames

This is a derived compatibility used in the reference comparison for Mœglin–Waldspurger I.6.3 (13), p. 164. The reference action on the simply connected term of a frame is conjugation by the first normalizer word after the original group action. The adjoint action is accessible through the cover.

`AbsoluteTorus.Cover.Equivariant` asks for the projection to commute with the action in one presentation. Testing on simple coroots suffices by `equivariant_of_simple`. `WordFrame.BasedMap` consists of a `PinnedMap` together with this property on each side.

Given simple weight coordinates in the source, the map on the simply connected term respects the action by injectivity of the target embedding, the frame action formula, and transport of the outer word. For a finite root system over an algebraically closed scalar field, lift an adjoint point through the cover. Commutativity with both projections now proves equivariance in degree one. To compare differentials, apply the target embedding and calculate with the projection and twist on the two groups. Thus `BasedMap.map` gives a map of complexes when the target has unrestricted regularity. `BasedMap.transport` uses this map for the two normalizer words, conjugator and origin. No separate permutation formula for the action on the absolute roots is needed.
