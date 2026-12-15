# A rapid remainder set with a compact right factor

`CentralCover.RadialRemainderSetStatement` fixes a maximal split torus and a generic cocharacter of a connected reductive group over a number field. It assumes a finite central cover of the adelic group with rational lift, the differential commutator hypothesis and a positive-size matrix representation. For the resulting standard parabolic family there are compatible radical lifts, a tagged norm-one fundamental set satisfying `IsRapidRemainderSet`, and a compact set $K$ in the cover. Every tagged representative factors as $u a k$, with $u$ in the lifted minimal radical, $a$ above the positive torus centralizing the minimal Levi and $k$ in $K$.

The tags determine which constant term to subtract. The rapid bound applies to smooth rationally invariant functions with a common polynomial growth exponent over all derivatives. The factorization requires no continuity of the choice of factors.

This strengthens `exists_rapidRemainderSet` by retaining the coordinates of the weak Siegel product. The positive torus commutes with the minimal Levi downstairs, so the compact Levi contribution can pass to the right. Properness of the projection absorbs all lift ambiguities into a compact preimage.
