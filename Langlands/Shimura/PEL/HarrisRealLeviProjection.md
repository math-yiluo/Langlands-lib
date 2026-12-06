# The real weight-zero projection in the Harris algebra

The real split generator \(X\) defines the commutator operator \(T(U)=XU-UX\) on the real algebra. At the distinguished place this operator acts in the Witt basis by the weight difference on each matrix entry. At all other places it acts by zero. The polynomial projector of `RankOneMatrixLeviProjection` therefore gives the weight-zero part of the distinguished matrix and leaves the other matrices fixed. It is continuous in the real module topology.

The involution reverses products, and the sum of \(X\) with its involution image is a real scalar. These two facts imply that the involution commutes with \(T\) and its real polynomial projector. Multiplicativity on elements whose distinguished Witt matrices have nonnegative weights follows from the matrix projection identity at the distinguished place and the unchanged matrices elsewhere. `HarrisRealLeviProjectionStatement` records these two compatibilities.
