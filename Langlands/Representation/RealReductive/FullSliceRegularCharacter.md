# Regular characters on the full zero group

When the zero group is the whole group, `fullSliceEquiv` identifies the slice with the group by inclusion. If the split Lie component also vanishes, the slice tests are precisely the smooth compactly supported functions. Testing against a smooth cutoff equal to one on a given compact set proves local integrability of the transported character.

`fullSliceCharacter_mul` gives covariance on the regular locus for left translation by an element that acts by a scalar and preserves regularity. Translating a smooth compactly supported test multiplies the integrated operator, hence its trace, by that scalar. Haar invariance and uniqueness against smooth tests give equality almost everywhere. Continuity on the open regular locus gives equality there at every point.

The trace character uses the convention of Knapp (1986), §X.1, printed pp. 333–334. The covariance argument is the one for regular trace representatives in `HarishChandraRegularCharacterNormalization`, applied to the zero-group slice and the regular locus of the real reductive group.
