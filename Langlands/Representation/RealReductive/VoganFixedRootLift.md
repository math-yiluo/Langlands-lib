# Real root lifts from compact fixed vectors

`VoganCartan.bracketCoefficient` pairs $[H,y]$ with a real linear form
and regards the answer as complex. When a nonzero real vector $y$ spans
a Cartan-stable line, choose the form to take value one on $y$.
Then the coefficient is the real Cartan weight of this line.
`exists_weight_of_line` extends it by `restrictWeight_bijective` and uses
`rootSpace_eq` to place $1\otimes y$ in the corresponding weight space.

For theta-stable data and a nonzero restricted weight $\alpha$ with a
compact fixed vector, `realRootLift_of_fixed` applies this construction
to the image of the vector under the real Levi inclusion. The Cartan
lies in the Levi, and its split part agrees with the split component of
the parabolic pair by `HasSplitExponent`. Hence every compact Cartan
vector belongs in the Levi to the compact zero space. It annihilates the
given vector, while the split Cartan acts with weight $\alpha$. The
decomposition `exists_cartan_compact_add_split` proves stability of the
line under the full Cartan.

The extended weight is nonzero because of its split restriction, and its
root space contains a nonzero element of the complex Levi. That element
spans the root space by `VoganCartan.IsRoot.finrank_eq_one`, so the whole
space belongs to the Levi. This gives every clause of `HasRealRootLift`.
Finally `fine_of_grading` uses `fine_of_fixed_lift` to obtain both tests
for `IsFineCompactType` from the grading bound at universes zero. The
argument derives the lift and the fineness test internally from the Cartan,
Levi and grading results above.
