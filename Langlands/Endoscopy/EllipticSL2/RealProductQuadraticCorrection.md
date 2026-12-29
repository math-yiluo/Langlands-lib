# Determining the correction on principal lifts

Let \(K\) be a number field and \(r\) a finite family of distinct real
places at which \(d\in K\) is nonsquare. Write \(T_i\) for each local
norm-one torus, \(p_i\) for `realPolar`, and \(\theta_i\) for prescribed
continuous complex characters of \(T_i\). For a unit \(x\) in the
quadratic algebra, write \(x_i\) for its image under `extendUnit`.

`polarFamily` consists of the smooth auxiliary characters
\(\rho_i(y)=\theta_i(p_i(y))^{-1}\). They satisfy `IsChi` when every
\(\theta_i(-1)=-1\). The homomorphism `polarProduct` is
\[
    C_\theta(x)=\prod_i\theta_i(p_i(x_i)).
\]
It cancels the product of the auxiliary comparison characters on
`principalPairs r x` by `auxiliaryMu_section`. The factorization of \(y\)
into its direction and a positive real scalar gives \(p_i(y)^2=y/\bar y\)
by `hilbertMap_scalarUnits` and `hilbertMap_torus`. Hence the local
squared parameter comparison holds, and `polarProduct_sq` gives
\[
    C_\theta(x)^2=\prod_i\theta_i((\operatorname{hilbertMap}(x))_i).
\]
These identities use the lift \(x\) itself. Only the displayed square
is expressed here in terms of its Hilbert image.

## From regular samples to all lifts

Assume \(d\) is nonsquare in \(K\), so \(L=K(\sqrt d)\) is a field.
Let \(\xi\) be a Hecke character of \(L\) and \(C_\xi\) its
`quadraticComplement`, the product of the finite and unselected infinite
components on principal lifts. Assume the family \(r\) is nonempty and
the sample set uses a neighbourhood \(W\) of the coordinates of some tuple
of torus points at a finite set of finite places of \(K\).

`quadraticSampleComparison_correction_iff` proves the equivalence of
the following two assertions.

* For every regular sample \(v\) in `globalSamples r S d W` and every
  lift \(x\in L^\times\) whose Hilbert image projects to \(v\),
  \(C_\xi(x)^2=\prod_i\theta_i(v_i)\).
* For **every** \(x\in L^\times\), \(C_\xi(x)=C_\theta(x)\).

The forward implication uses `quadraticSampleComparison_polar_iff` to
recover the oriented components \(\rho_i\). Cancellation in `quadratic_product`
then determines the full value on each lift. The reverse implication follows
from `polarProduct_sq`. This determination uses the fact that the factors
come from a Hecke character. No sign condition on \(\theta\) is needed
for the equivalence.

If \(K\) is totally real and \(r\) is surjective,
`quadraticSampleComparison_finite_iff` gives the same equivalence using only
the full product over finite places of \(L\), by `quadraticComplement_eq_finite`.
Under the additional sign condition \(\theta_i(-1)=-1\) at every place,
`exists_polarProduct_finite` applies `exists_quadraticChi_finite` to obtain
one Hecke character with these oriented components and this full finite
product on every lift.
