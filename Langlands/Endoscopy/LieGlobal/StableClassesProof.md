# Proof of the two levels of orbit indexing

The geometric adjoint action gives an equivalence relation on rational vectors by extending both vectors to $K$. In the quotient take the subset of classes containing a member of $P$. This index is countable, and choosing one such member in each class gives `StableBases`.

Each chosen transporter gives a rational endpoint by Galois descent. Conversely, given $Y\in C_K(X)$, a geometric conjugator from $X_K$ to $Y_K$ is a transporter because its endpoint is fixed. The descended endpoint equals $Y$ by injectivity of scalar extension. The chosen transporter for its class has rationally conjugate endpoint by `Weighted.GeometricLie.rationalClass_eq_iff`. The reverse direction of the same criterion shows that rational conjugacy of two chosen endpoints for a fixed base implies equality of their classes.

Finally rational conjugacy extends to $K$ by naturality of the adjoint action. If two endpoints are rationally conjugate, their bases are therefore geometrically conjugate, hence have equal indices. The fixed-base criterion now gives equality of the full dependent pairs.
