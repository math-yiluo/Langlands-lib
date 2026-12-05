# Euclidean geometry of the interval centres

An interval of length \(m_i\) has \(m_i\) block coordinates. Each of them
has the same imaginary translation \(z_i\). `intervalCentreExpand`
repeats \(z_i\) in these coordinates. For nonempty intervals the map
is injective, since any block in interval \(i\) reads back \(z_i\).
`intervalCentreEuclideanEquiv` identifies the centre space with the
range of this map, equipped with the inner product inherited from the
Euclidean space of block parameters.

`norm_sq_intervalCentreEuclideanEquiv` computes the squared norm as
\(\sum_i m_i z_i^2\). The truncation by the norm of the imaginary
block parameters is therefore a closed ball in the range of
`intervalCentreExpand`. The central equation on the domain is
\(\sum_i m_i d_i z_i=0\), where \(d_i\) is the common rank of the
blocks in interval \(i\).

`intervalCentreDirection` starts from the coordinate vector at an
interval \(t\) and subtracts the common translation
\(m_t d_t/\sum_i m_i d_i\) from all its coordinates. This places it
in the centre plane and preserves all coordinate differences.
`intervalCentreDirection_difference` computes a difference as
\(\mathbf{1}_{i=t}-\mathbf{1}_{j=t}\). With another interval present,
the difference at that pair shows that the direction is nonzero.
`exists_unit_intervalCentreDirection` expands and normalizes this
vector. Its difference between \(t\) and any other interval is a
common positive number, and its differences between two other
intervals vanish.

These are the imaginary coordinates for the spherical truncation
of Mœglin–Waldspurger and the real direction used to move the
distinguished singleton relative to the remaining intervals. The
coordinate calculation applies to any distinguished interval. The
norm comes from repeating the centre coordinates in the original
Euclidean block parameter space.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. École Norm. Sup. 22 (1989), 605–674,
§II.2, pp. 645–647, and §III.6, pp. 659–660.
