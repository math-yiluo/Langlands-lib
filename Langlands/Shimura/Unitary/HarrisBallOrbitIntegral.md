# Orbit integrals of groups acting on the negative-line ball

Let \(B=\{z\in\mathbb C^r:|z|^2<1\}\) be the ball `harrisNegativeBallSet r`, with
\(|z|^2=\sum_i|z_i|^2\) (`harrisBallNormSq`). Let \(J\) be the signature matrix
`signatureMatrix (r+1) r`, and let \(dV_{\mathrm{inv}}=(1-|z|^2)^{-(r+1)}dV\) be the
invariant measure `ballMeasure r` of the module `HarrisBallMeasure`. Write \(a\cdot z\)
for the fractional map `harrisBallCoordinates (a, z)`.

This module turns the generic comparison of the module
`Langlands.MeasureTheory.Group.OrbitIntegralComparison` into a statement about groups acting
on \(B\). It also bounds the entries of a matrix that moves the origin a bounded distance,
which is what one needs to show that the constant in the comparison is finite.

## The closed ball of radius 1/2

`ballQuarterSet r` is the set \(K_0=\{z:|z|^2\le 1/4\}\). The file proves that it lies in
\(B\) (`ballQuarterSet_subset`), is closed and compact (`isClosed_ballQuarterSet`,
`isCompact_ballQuarterSet`), and has positive and finite invariant measure
(`ballMeasure_ballQuarterSet_pos`, `ballMeasure_ballQuarterSet_lt_top`). Positivity holds
because \(K_0\) contains the nonempty open set \(|z|^2<1/4\). Finiteness holds because
\(K_0\) is a compact subset of \(B\).

## Orbit integrals

Let \(H\) be a group with a measurable structure, and let
\(m:H\to M_{r+1}(\mathbb C)\) be a monoid homomorphism.

- `ballOrbitConstant μ m` is the constant
  \[
    C(\mu,m)=\frac{\mu\{g\in H: m(g)\cdot 0\in K_0\}}{V_{\mathrm{inv}}(K_0)}\in[0,\infty].
  \]
- `map_inv_eq_matrix_inv`: \(m(g^{-1})=m(g)^{-1}\), because
  \(m(g^{-1})m(g)=m(1)=1\).
- `measurable_ballOrbitAction`: if every entry \(g\mapsto m(g)_{ij}\) is measurable, then
  \((g,z)\mapsto m(g)\cdot z\) is measurable on \(H\times\mathbb C^r\). The coordinates of
  \(a\cdot z\) are quotients of entries of \(a\,(z,1)^T\).

`lintegral_ballOrbit_inv_eq` makes the following assumptions:

- \(H\) is a measurable group (`MeasurableMul₂`, `MeasurableInv`);
- \(\mu\) is s-finite and both left and right invariant;
- every \(m(g)\) preserves the form, \(m(g)^*Jm(g)=J\);
- the entries of \(m\) are measurable;
- the action is transitive on \(B\): every \(z\in B\) is \(m(g)\cdot 0\) for some \(g\).

Then for every measurable \(\psi:\mathbb C^r\to[0,\infty]\),
\[
  \int_H\psi\bigl(m(g^{-1})\cdot 0\bigr)\,d\mu(g)=C(\mu,m)\int_B\psi\,dV_{\mathrm{inv}}.
\]

The proof applies `Langlands.lintegral_orbit_inv_eq`
with the action \(g\cdot z=m(g)\cdot z\), base point \(0\) and \(K=K_0\). Its hypotheses
are checked as follows:

- Each \(z\mapsto m(g)\cdot z\) preserves \(V_{\mathrm{inv}}\)
  (`measurePreserving_harrisBallCoordinates`).
- \(m(g^{-1})\cdot(m(g)\cdot z)=z\) for \(z\in B\)
  (`harrisBallCoordinates_inv_harrisBallCoordinates`, with
  `map_inv_eq_matrix_inv`). This holds almost everywhere because \(V_{\mathrm{inv}}\) is
  carried by \(B\) (`ballMeasure_compl`).
- The action law at the origin, \(m(g)\cdot(m(h)\cdot 0)=m(gh)\cdot 0\), is the Library's
  composition law `harrisBallCoordinates_mul`. It applies because \(j(m(h),0)\ne0\)
  (`ballDenom_ne_zero`).
- For the section, the proof chooses for each \(z\in B\) some \(g\) with
  \(m(g)\cdot 0=z\), and takes \(1\) outside \(B\). The generic comparison does not need
  the section to be measurable.

`ballOrbitConstant_lt_top`: if \(H\) carries a topology for which \(\mu\) is finite on compact
sets, and the set \(\{g: m(g)\cdot 0\in K_0\}\) is compact, then \(C(\mu,m)<\infty\).

## Entries of matrices moving the origin a bounded distance

Let \(a\) satisfy \(a^*Ja=J\).

- `harrisColumnPairing_self`: the form of a column with itself is
  \(\sum_{i<r}|x_i|^2-|x_{r}|^2\), where \(x_r\) is the last coordinate.
- `star_preserves`: \(a^*\) also preserves the form, that is \(aJa^*=J\). Indeed
  \((Ja^*J)a=J(a^*Ja)=J^2=1\), so \(Ja^*J\) is also a right inverse of \(a\).
- The column and row identities, from the invariance of the form applied to standard basis
  vectors by \(a\) and by \(a^*\):
  - `sum_normSq_col`: \(\sum_{k<r}|a_{kj}|^2-|a_{rj}|^2=J_{jj}\);
  - `sum_normSq_col_last`: in the last column, this is \(-1\);
  - `sum_normSq_row_last`: \(\sum_{k<r}|a_{rk}|^2-|a_{rr}|^2=-1\);
  - `sum_normSq_row_castSucc`: \(\sum_{k<r}|a_{ik}|^2-|a_{ir}|^2=1\) for \(i<r\).

`normSq_le_of_mem_ballQuarterSet`: if moreover \(a\cdot 0\in K_0\), then every entry
satisfies \(|a_{ij}|^2\le 4/3\). The proof writes \(\delta=|a_{rr}|^2\) and
\(S=\sum_{k<r}|a_{kr}|^2\).

1. The last-column identity gives \(S=\delta-1\), so \(\delta\ge1\).
2. Since \(a\cdot 0=(a_{kr}/a_{rr})_k\) (`harrisBallCoordinates_zero_apply`), we have
   \(|a\cdot 0|^2=S/\delta\le1/4\). Together with step 1 this gives \(\delta\le4/3\) and
   \(S\le1/3\).
3. The last row: \(\sum_{k<r}|a_{rk}|^2=\delta-1\le1/3\), and \(|a_{rr}|^2=\delta\le4/3\).
4. A row \(i<r\): \(\sum_{k<r}|a_{ik}|^2=1+|a_{ir}|^2\le1+S\le4/3\), and
   \(|a_{ir}|^2\le S\le1/3\).

## Provenance

The comparison of Haar integrals with integrals on a homogeneous space is the standard
uniqueness argument for invariant measures, specialized here to the action of a group of
type \(U(r,1)\) on the unit ball by fractional linear maps. The entry bound is an elementary
computation with the row and column identities of a matrix preserving a Hermitian form of
signature \((r,1)\). All statements are derived and proved here.
