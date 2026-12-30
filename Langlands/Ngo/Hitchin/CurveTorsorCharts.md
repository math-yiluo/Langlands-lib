# Lifting torsors with generically toric source, target and kernel

`CurveTorsorLifting.lift` concerns a surjective, locally finite type homomorphism $q:H\to G$ of smooth affine group schemes on a smooth proper geometrically connected curve $S$ over an algebraically closed field $k$. Suppose that for every field point with image in a given nonempty open $O$, the pullbacks of $H$, $G$ and $\ker q$ are tori. Every $G$-torsor $R$ then admits an equivariant map from an $H$-torsor along $q$.

The proof combines the generic arguments of `CurveRationalLifts` with the gluing criterion of `CurveTorsorLifting`. Smoothness and geometric connectedness make $S$ integral. Since its generic point lies in $O$, the torsor admits a frame $s$ on a nonempty open $U$. The complement of $U$ consists of finitely many closed points by Noetherianity and the dimension bound.

## Neighbourhoods of the missing points

For a point $x$ outside $U$, use its $k$-point and lift it to $R$ by surjectivity and local finite type over an algebraically closed field. The torsor is smooth, so `FrameCoordinates.extend_at` constructs an étale neighbourhood on which this lift extends. Take the open connected component through a point over $x$ and then an affine open around that point. The connected component is smooth over the field, hence integral. This gives `local_frame`, with an integral affine étale neighbourhood $d:D\to S$ and a frame $t$ there.

The map $d$ is open, so $V=d^{-1}(U)$ is nonempty. It is an integral curve, since it is a nonempty open in the affine smooth curve $D$ and is quasi-compact by Noetherianity. The same openness argument applied to $V\to S$ shows that its generic point maps into $O$. Simple transitivity gives the unique change of frame carrying $s$ to $t$ over $V$. The lemma `lift_point_on_open` lifts it through $q$ over some nonempty open $W\subseteq V$.

## Shrinking and gluing

The key observation in `shrink` is that $V\setminus W$ is a subset of the finite complement of $W$ in $D$, whose points are all closed in $D$. Consequently $T=D\setminus(V\setminus W)$ is open, contains every point of $D$ above $x$, and satisfies $T\cap V=W$. Restricting $t$ to $T$ thus gives a lifted change of frame on the full overlap. This constructs `local_chart` at $x$. Each resulting étale neighbourhood has a rational point over $x$. Applying `of_charts` to these data produces the desired torsor and map.
