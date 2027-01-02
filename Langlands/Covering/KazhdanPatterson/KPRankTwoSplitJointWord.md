# Ordinary joint tests as spherical words

Let $K$ be a number field and $V$ a finite set of finite places. Take joint
finite data for a rank-two cover, and an archimedean source such that the
initial full ordinary test is continuous and compactly supported. For a list
of spherical letters outside $V$, `splitJointTest` bundles the ordinary
function on the determinant norm-one group obtained by inserting the letters
and integrating over the positive split centre. The centre integral uses a
chosen Haar measure and the ordinary normalizing scalar $1$.
`splitJointTest_eq` identifies it with the joint linear test formed from the
split-averaged archimedean source and the modified finite factors.

If the initial linear factor is the spherical unit at every place outside
$V$, `splitJointTest_word` proves `SplitSphericalWord` for this family. This
is a consequence of the ordinary insertion and split-averaging formulas.
The initial unit supplies left invariance on the full adelic group, and
translation through the split integral gives the invariance on the norm-one
group. `kpTraceInsert.split` converts the full convolution into insertion
through `splitPlaceHom`. Finally, `splitSphericalWord_of_insert` propagates
the initial invariance by induction. At the place of the new letter the
change of variables by left multiplication uses the left invariance of the
letter. At distinct places the inserted elements commute before and after
projection to the norm-one group.
