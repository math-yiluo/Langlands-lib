# The two CM polarization determinants in integral coordinates

`VirtualCMModel.exists_geometricPeriod_index` proves
`GeometricPeriodIndexStatement`. Start with the polarization `ofDvr`
and the rational CM action `modelAction` over the trait. Apply
`InitialPolarization.averageDegree` there to choose a single isogeny of
constant degree $N>0$ representing $n>0$ times the averaged polarization.
`IsAverageModel.pull` carries this equality and degree to the complex fibre
and, by two successive base changes, to the geometric special fibre.
`modelAction_geometric` identifies the latter action.

Use `regularCMFrame` and `InitialPolarization.complexDegree` on the complex
fibre. The resulting initial Riemann form $\Omega$ provides the away frame.
Transport the frame from the complex point to the geometric special point
by `regularAwaySpecialize` on the trait, using invertibility of all levels
prime to $p$. The second Riemann form $\Omega'$ has integral determinant
of absolute value $N$. Its normalized form is $n$ times the average of the
normalized form of $\Omega$.

In a rational CM basis and an integral period basis, let $D$ give the
period coordinates of the CM basis vectors and $G$ the averaged Gram
matrix. Write $A$ for the integral Gram matrix of $\Omega'$. The lemma
`period_det` uses `LinearMap.BilinForm.toMatrix_comp` to obtain
$$
  nG=D^{\mathsf T}(-A)D,\qquad
  n^m\det G=\det D\cdot z\cdot\det D,
  \quad z=\det(-A),\quad |z|=N,
$$
where $m$ is the size of the common basis index type. The minus sign is
part of the definition of the normalized period form. The inverse frame
shows that $D$ has nonzero determinant.

On the special fibre use the dual of the scalar extension of the given
Witt basis to evaluate the frame operator. The lemma `frame_order` uses
linearity of the contravariant pullback to identify the matrix for the
specialized isogeny with $nO$, for $O$ the matrix of the rational average.
`VirtualDatum.frameDegree` gives $\det(nO)\ne 0$ and
$v_p(\det(nO))=v_p(N)$ using the integral duality comparison.

Finally `order_nat` computes the Witt order of a positive integer by
factoring off its exact power of $p$. The remaining factor has valuation
one in multiplicative notation. In `order_int` the sign drops out. Thus
$z$ and $\det(nO)$ have the same order. `compare_orders` proves both
nonvanishing assertions, maps the rational equality into Witt fractions,
and cancels the order of $n^m$ to give
$$
  v_p(\det G)=v_p(\det O)+2v_p(\det D).
$$
