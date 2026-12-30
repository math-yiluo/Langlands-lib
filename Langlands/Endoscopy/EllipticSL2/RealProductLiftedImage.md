# Transfer image on lifts of real torus products

For each selected real place let $D_i$ be a `Presentation` as in
`RealConeLift`. A test in this presentation comes from an ordinary torus
test by an equivalence. Its value on a lift is the ordinary value at the
projection times a specified nonzero weight. Write $p(y)$ and $u(y)$ for
the tuple of projections and product of weights from `RealProductLift`.

`PureLift` combines such tests with a finite Schwartz–Bruhat test.
`descendPair` applies the inverse test equivalences and keeps the finite
factor. For a formal finite sum $q$, `liftedValue` evaluates at a local
finite tuple $w$ in the sampling region and a tuple of lifts $y$.
If $q_0$ is the pushforward along `descendPair`, `liftedValue_eq` gives

$$
 L_q(w,y) = q_0(w,p(y))u(y).
$$

The proof uses `read_transport` on each term and linearity, including
addition of coefficients with the same descended product.

`LiftedAgreement` tests regular rational rows with one lift $σ(v)$ of
each row's real projection. It compares $L_q$ with the group row sum
multiplied by $u(σ(v))$. When the lifts project as specified,
`liftedAgreement_iff` cancels this unit and obtains `RegularAgreement`
with $q_0$. This calculation needs no Haar property.

## Inversion and the image

`LiftedInvariance` requires

$$
 L_q(w,y')u(y)=L_q(w,y)u(y')
$$

whenever $p(y')$ is obtained from $p(y)$ by inverting any selection of
real coordinates. If the projection of tuples is surjective, this is
exactly invariance of the ordinary evaluation of $q_0$ under independent
inversions. Indeed, `liftedInvariance_iff` cancels the two weights and
lifts both points. It requires no group operation on the lift spaces.

Assume a number field, a nonempty finite selection of distinct real
places, nonsquareness of the radicand globally and at each selected real
place, an open finite sampling region and surjectivity of the projection.
Use nonzero real character and pinning parameters and Borel Haar measures
on the real groups. With any measures on the tori,
`liftedAgreement_iff_all` identifies agreement on the specified regular
lifts with equality on **all** lifts over every local finite tuple in the
region, including singular tuples. This follows by applying
`regularAgreement_iff_torusValue` to $q_0$.

With Haar measures also on the tori, `exists_liftedAgreement_iff` shows
that some group sum agrees exactly when `LiftedInvariance` holds.
`exists_uniformLiftedSource` composes `descendPair` with the map of
`exists_uniformSource` from `RealProductImage`. Its pushforward gives a
single choice valid simultaneously for every open region, every valid
selection of regular lifts and every sum satisfying the criterion there.
