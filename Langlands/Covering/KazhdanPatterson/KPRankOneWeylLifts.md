# Weyl elements of a simple root on the cover

This module contains the group-theoretic input for the rank-one case of
Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
Theorem I.2.6 (printed pp. 67–68, PDF pp. 34–35). The computation takes
place inside the cover of \(\mathrm{GL}_{s+1}(F)\) given by a central
two-cocycle \(\sigma\) with the torus formula `torusPairing H c`.

Fix a simple root \((i,i+1)\). Write \(\tilde u(a)\) and \(\tilde u^-(a)\)
for the upper and lower power lifts `kpTransvectionPowerLift` of the
transvections in the positions \((i,i+1)\) and \((i+1,i)\). Both are
additive in \(a\) (`kpTransvectionPowerLift_simple_mul`,
`kpTransvectionPowerLift_simple_symm_mul`; this uses \(n\ne0\) in \(F\)).

## The Weyl element \(W_t\)

`kpSimpleWeylLift i t` is \(W_t=\tilde u(t)\,\tilde u^-(-t^{-1})\,\tilde u(t)\)
for \(t\in F^\times\). It lies over the permutation matrix of the simple
reflection times the diagonal matrix with entries \(-t^{-1},t\) in
positions \(i,i+1\) (`projection_kpSimpleWeylLift`).

- `kpSimpleResidueChangeLift_eq_inv_mul`: for a lift \(g\) of the
  reflection, the diagonal lift \(\gamma_t\) of the module
  `Langlands.Covering.KazhdanPatterson.KPSimpleResidueLifts` is
  \(g^{-1}W_t\).
- `kpSimpleWeylLift_inv`: \(W_t^{-1}=W_{-t}\).
- `conj_kpSimpleWeylLift_of_diagonal`: conjugating \(W_t\) by an element
  over a diagonal matrix rescales its parameter.
- `inv_kpSimpleWeylLift_mul_mul`:
  \(W_t^{-1}\tilde u(a)W_t=\tilde u^-(-at^{-2})\).
- `kpTransvectionPowerLift_symm_eq_conj`: the lower power lift is the
  conjugate of the upper one by a lift of the reflection
  (`exists_lift_simpleSwap` provides one).

The two rank-one Gauss identities are:

- `kpTransvectionPowerLift_eq_weyl`:
  \(\tilde u(t)=\tilde u^-(t^{-1})\,W_t\,\tilde u^-(t^{-1})\);
- `kpTransvectionPowerLift_symm_eq_weyl`:
  \(\tilde u^-(v)=\tilde u(v^{-1})\,W_{-v^{-1}}\,\tilde u(v^{-1})\).

`kpTransvectionPowerLift_symm_mul_eq` is the rank-one Bruhat
decomposition on the cover. For \(t\ne0\) and \(p=1+ut\ne0\),
\[
\tilde u^-(u)\,\tilde u(t)=\tilde u(t/p)\,\bigl(W_{-t/p}W_t\bigr)\,
\tilde u^-(u/p).
\]
The middle factor lies over the diagonal matrix of the coroot of
\((i,i+1)\) at \(p^{-1}\) (`projection_kpSimpleWeylLift_mul`).

## Power scaling

- `kpDiagonalWeylPullback_simpleSwap_kpRootDiagonal`: the Weyl pullback
  along the reflection exchanges the two coroots of the simple root.
- `kpSimpleWeylLift_pow_mul`: \(W_{y^nt}\) is \(W_t\) multiplied by the
  central power section `kpTorusPowerSection` of the coroot at \(y\). It
  uses the scaling of \(\gamma_t\) in
  `Langlands.Covering.KazhdanPatterson.KPSimpleResidueLifts`.
- `kpSimpleWeylLift_mul_of_inv_eq_pow`: if \(p^{-1}=w^n\), then the torus
  element \(W_{-t/p}W_t\) is the central power section of the coroot at
  \(w\).

## The torus element and scalar values

`torusOfProjection` regards an element over a diagonal matrix as an
element of the covered torus. `torusOfProjection_coe`,
`torusUnits_torusOfProjection` and `torusUnits_kpSimpleWeylTorus` give
the underlying element of the cover and the diagonal entries.

- `kpSimpleWeylTorus i t p` is \(W_{-t/p}W_t\) as an element of the
  covered torus.
- `kpCoordinateTorus a d` is the cocycle section of the diagonal matrix
  with \(d\) in position \(a\) and \(1\) elsewhere.
- `kpSimpleWeylTorus_mul_left`: dilating \(t\) by \(d\) conjugates the
  torus element by the coordinate element at \(i\).

For an inducing datum \(P\), with scalar values \(S\) and root power
character \(\chi\) of \((i,i+1)\):

- `KPPrincipalSeriesCharacter.scalarValue_kpTorusPowerSection_mul`:
  \(S(\mathcal P(\alpha^\vee(w))\,y)=|w|^n\chi(w)S(y)\). Here
  \(|w|^n\) is the half modulus of the \(n\)-th power of the coroot.
- `KPPrincipalSeriesCharacter.scalarValue_kpSimpleWeylTorus_mul_left`:
  dilating the parameters of \(W_{-t/p}W_t\) by \(d\) multiplies scalar
  values by \(\varepsilon(H(p^{-1},d))\). The commutator in the covered
  torus is computed by `torusCommutatorPairing`, and the pairing \(H\) is
  assumed skew.
