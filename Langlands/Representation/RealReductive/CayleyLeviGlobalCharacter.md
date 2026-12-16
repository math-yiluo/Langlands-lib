# Component formula for the full Cayley Levi

`HasCentralComponentSum` relates a function Φ on a real reductive group M
to a function ψ on its identity component H. Fix a finite family of compact
elements \(r_j\). At each regular point either Φ vanishes on a neighborhood
or the point belongs to a central translate \(zH\) on which

\[
  \Phi(zx)=a\sum_j \psi(r_j^{-1}x r_j)
\]

for every regular \(x\in H\). The scalar and central element can depend on
the point. This form of the identity allows the same conjugators to be used
for all the central translates.

`exists_centralComponentSum_of_wallLeviSeries` gives the formula for the
Weyl-normalized regular character of `IsWallLeviSeries`. The connected
character is Weyl-normalized too and comes with the prescribed discrete-series
parameter and character formula. The connected measure is the component slice
measure of the one used for the full Levi.

The proof uses the defining induction model. Write U for H enlarged by the
central coroot sign. The representatives `compactNormalizerRep` for M/U lie in
the maximal compact subgroup. The subgroup U contains the open subgroup H,
hence is open and closed. Off U the character vanishes locally on the regular
set by `regularCharacter_eq_zero_off_finiteIndexModel`. In U each point is
a product of an element of H with a power of the sign. The sign acts by a
scalar by `wallLeviSign_action_of_induced`, and its square is one, so every
power also acts by a scalar. `normalizedZeroLeviCharacter_mul_of_mem_center`
extracts that scalar. On H, `wallLeviComponentSum_eq_of_induced` computes the
character from the connected trace density. Invariance of the discriminant
under conjugation and `weylDiscriminant_identityComponent` put the normalization
factor inside the sum.
