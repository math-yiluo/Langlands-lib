# Simultaneous equivariant jet interpolation

Consider a diagonal pencil of positive exponent $n$, a system of homogeneous toral generators $T_i$ of degrees $d_i$, and an action of the deck group by root datum automorphisms that acts linearly on these generators. Write $M_\xi$ for the matrix of the action in the convention of `InvariantMatrix`.

On a marked fibre let $y_{i,j}(o)$ denote the coefficient prescribed for generator $i$ at order $j$ and split branch $o$. `JetData` requires the two identities

$$y_{i,j}(Fo)=F(y_{i,j}(o)),\qquad
  y_{i,j}(o\cdot\xi)=\sum_l (M_\xi)_{il}y_{l,j}(o).$$

Here $F$ is arithmetic Frobenius. `eventually_jetSections` allows independent lengths $N$ and $M$ for the two marked fibres. For all sufficiently large $m$, **every** pair of such systems of data is realized by sections of degrees $m d_i$ transforming according to the same matrices. A section means a pair of functions satisfying the transition equation of `DiagonalSections`.

The proof derives this result from `Supported.eventually_interpolate`. The evaluation map `jetPair` is the product of the two coefficient maps of `DiagonalJetDescent`. If the two functions are divisible by the respective parameter powers, the coefficient formula for multiplication by $X^N$ or $X^M$ gives zero. Thus the map is supported on the prescribed jets. Its compatibility with pullback along translations follows from `FibrePoint.translate_atOrder`. Frobenius compatibility puts each pair of prescribed jets in its range, and the second identity gives compatibility with the action on that range. Finally the deck group has order $n$, which is a unit over the base field since the splitting field contains a primitive $n$th root of unity. These facts give the stated uniform interpolation by the finite-dimensional data and averaging argument of `DiagonalInterpolation`.
