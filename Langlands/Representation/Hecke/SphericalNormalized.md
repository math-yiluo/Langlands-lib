# Square normalization of an alcove double coset

For a compact open subgroup $I$, let $m_g$ denote the indicator of $IgI$
divided by its Haar volume. Let $Q_g$ be the square root of the index of
this double coset, so $Q_g^2=\mu(IgI)/\mu(I)$. The element `normalized` is
$N_g=Q_g m_g$. Multiplying by $Q_g$ gives the standard double coset element
whose indicator is divided by $\mu(I)$. Both the operator and its scale depend
only on the double coset.

The function $N_g$ is real, and pointwise $\overline{N_g}N_g=m_g/\mu(I)$.
The pairing at the identity from `SphericalSquareBound` therefore gives
$(N_g^*N_g)(1)=1/\mu(I)$, the value of the corner identity. Distinct double
cosets are disjoint and give pairing zero. If $I\le K$ and $g\in K$, the
support of $m_g$ is contained in $K$. Convolving with the averaging idempotent
of $K$ integrates a constant translate against $m_g$, so $N_g$ acts on
that idempotent by $Q_g$.
