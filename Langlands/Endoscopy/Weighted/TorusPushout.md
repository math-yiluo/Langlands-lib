# Separating the ordinary pairing

The two geometric sequences in `TorusPullback` can also be used on the
parameter side. Write $i_0,j_0,q_0$ for inclusion, section and projection
in the first sequence. The retraction $r$ onto its kernel satisfies

$$
  i_0 r(x) = x / j_0(q_0(x)),\qquad
  r(w x)=w r(x)\,D_w(q_0(x)).
$$

The second formula uses the defect of $j_0$. For the kernel map $b$
called `coroot`, the formula makes `fromMiddle`

$$
  x\longmapsto (b(r(x)), q_0(x))
$$

equivariant for the enlarged action. Since the differential kills the
image of $b$, this gives a map on parameter complexes if continuous
cochains have regular images.

`Coordinates.separate` applies this to the character contribution in the
transfer factor of Mœglin–Waldspurger I.2.2. It assumes compatible
lifts on the point and parameter sides and regularity of the reduced
representatives. Two naturality squares give the factorization in
`TorusEnlargement.pair`. A third square for the projection and
`inclusion` identifies the first factor with the ordinary pairing
of the chosen geometric lift and the middle term parameter. The second
factor pairs the two reduced representatives in the full complexes.
