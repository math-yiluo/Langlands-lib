# Integrability of regular unit orbital integrals on similitude groups

Let \(C\) be a `SimilitudeModel S n` with similitude group \(G\) = `C.G`, multiplier
\(c\) = `C.multiplier`, matrix map \(g\mapsto m_g\) = `C.matrixUnit` into the matrix units
\(H\) = `C.unitary.H` of the underlying unitary datum, and hyperspecial level \(K\) = `C.K`.
For \(x\in G\) the ordinary unit orbital integral is
\[
\int_{G_x\backslash G}\mathbf 1_K(g^{-1}xg)\,dg ,
\]
and Kottwitz's orbit formula (`unitOrbitFormula_of_compatible` in
`Langlands.BaseChange.Unitary.KottwitzUnitOrbitFormula`; R. E. Kottwitz, *Base change for unit
elements of Hecke algebras*, Compositio Math. 60 (1986), §1, printed pp. 240–241;
`kottwitz-1986-base-change-unit-elements`) shows that it is integrable as soon
as only finitely many double cosets \(G_x gK\) satisfy \(g^{-1}xg\in K\). This file proves that
finiteness, and hence integrability, for regular semisimple similitudes. It follows the argument
of `Langlands.BaseChange.Unitary.RegularUnitIntegrability` for unitary groups, with two changes:
the fibre also fixes the multiplier, and the inverse adjoint of a similitude is its matrix divided
by its multiplier instead of the matrix itself.

## Statements

- `finite_compactOpenDoubleCosets_of_locallyConjugate K hK x hS hxS hloc`: let \(G\) be a
  topological group, \(K\) a compact open subgroup and \(x\in G\). Let \(S\subseteq G\) be closed
  and contain every conjugate \(g^{-1}xg\) (`hxS`), and suppose every \(y\in S\) has a
  neighbourhood in \(S\) whose points are all of the form \(kyk^{-1}\) with \(k\in K\) (`hloc`).
  Then `compactOpenTwistedDoubleCosets (MonoidHom.id G) x K`, the set of double cosets
  \(G_x gK\) with \(g^{-1}xg\in K\), is finite.
- `UnramifiedUnitaryDatum.centralizerCommGroup D hγ`: for a regular semisimple \(\gamma\) in the
  matrix units `D.H` of an `UnramifiedUnitaryDatum`, the commutative group structure on its
  centralizer.
- `SimilitudeModel.twist_matrixUnit C g`: the inverse adjoint `C.unitary.twist` of \(m_g\) equals
  \(c(g)^{-1}m_g\), with \(c(g)\) viewed as a central scalar unit.
- `SimilitudeModel.regularFibre C x`: the set of \(y\in G\) with \(c(y)=c(x)\) and with each
  matrix component of \(m_y\) having the same characteristic polynomial as that of \(m_x\).
- `SimilitudeModel.conj_mem_regularFibre C x g`: \(g^{-1}xg\) lies in the fibre of \(x\).
- `SimilitudeModel.isClosed_regularFibre C x`: when \(S\) is Hausdorff, the fibre is closed.
- `SimilitudeModel.finite_regularUnitDoubleCosets C x hx`: when \(S\) is a Hausdorff topological
  ring, \(n\ge 1\) and \(m_x\) is regular semisimple, the double cosets \(G_x gK\) with
  \(g^{-1}xg\in K\) are finite in number.
- `SimilitudeModel.integrable_regularUnit C x hx μ hμ o`: under the same hypotheses on \(S\) and
  \(n\), let \(X\subseteq G\), \(x\in X\) regular semisimple (`C.IsRegularSemisimple`), \(\mu\) a
  Haar measure on \(G\) with \(\mu(K)=1\), and `o` a `RegularOrbitalMeasures (MonoidHom.id C.G) μ X`.
  Then the orbit function of the spherical unit `C.sphericalUnit` at \(x\) is integrable for the
  quotient measure `o.quotient x`.

## Proof

*Finiteness from local conjugacy.* The set \(T=S\cap K\) is compact. For \(y\in S\) the
\(K\)-conjugates of \(y\) lying in \(S\) form an open subset of \(S\): by `hloc` each of its points
has a neighbourhood of \(K\)-conjugates, and \(K\) is a group. These sets cover \(T\), so finitely
many of them, for points \(y_1,\dots,y_m\), cover it. Send a contributing double coset with
representative \(g\) to an index \(i\) with \(g^{-1}xg\) conjugate to \(y_i\) under \(K\). If two
double cosets with representatives \(g,g'\) receive the same index, then
\(k\,g^{-1}xg\,k^{-1}=g'^{-1}xg'\) for some \(k\in K\); so \(c=g'kg^{-1}\) commutes with \(x\)
and \(g'=cgk^{-1}\), and the two double cosets coincide. The coding is injective into a finite
set.

*The fibre.* The multiplier is multiplicative and central, so it is constant on conjugates; the
characteristic polynomials of the components are conjugation invariant
(`component_charpoly_conj`). The fibre is closed because the multiplier and the coefficients of the
characteristic polynomials (`charpolyCoeffs`) depend continuously on \(y\). From
\(m_g\,m_g^{*}=c(g)\) one gets `twist_matrixUnit`.

*Local conjugacy.* Fix \(y\) in the fibre of a regular semisimple \(x\) and write \(s=c(y)\).
For \(z\) near \(y\) in the fibre, the unitary-group argument (`exists_tendsto_conjugator` in
`RegularUnitIntegrability`) gives matrix units \(a(z)\to 1\) with eventually
\(a(z)m_ya(z)^{-1}=m_z\). Since \(c(z)=s\) and \(s\) is central, `twist_matrixUnit` applied to
\(y\) and \(z\) shows that \(p(z)=a(z)^{-1}\,\mathrm{twist}(a(z))\) commutes with \(m_y\). The
centralizer of \(m_y\) is commutative (`centralizerCommGroup`), and \(\sigma(t)=\mathrm{twist}(t)^{-1}\)
is a continuous involutive automorphism of it, fixing \(p(z)\); and \(p(z)\to 1\). The
centralizer is homeomorphically isomorphic, by evaluation at roots of the characteristic
polynomials, to the product of the unit groups of the finite reduced algebras
\(B_w[T]/(\chi_w)\), so the square-map properties of those unit groups
(`squareMapProperties_finiteAlgebra`, reducedness from `regularMatrixCentralizerAlgebra`) hold for
it. The square-root lemma `eventually_exists_fixed_sq` (`RegularUnitCentralizerPowers`) then
gives, eventually, a \(\sigma\)-fixed \(v\) in the level `C.unitary.KH` of \(H\) with \(v^2=p(z)\). The element
\(k=a(z)v\) satisfies \(\mathrm{twist}(k)=\mathrm{twist}(a(z))v^{-1}=a(z)p(z)v^{-1}=k\), so it is
unitary; it lies in the level, and \(km_yk^{-1}=m_z\) because \(v\) commutes with \(m_y\). Its
image under `C.unitaryInclusion` lies in \(K\) and conjugates \(y\) to \(z\), since the matrix
map is injective.

`finite_regularUnitDoubleCosets` is the first statement with \(S\) the fibre of \(x\) and the
compact open level \(K\). For `integrable_regularUnit`, \(G\) is second countable
(`secondCountableTopology_similitudes`), the centralizer of \(x\) is closed, hence locally
compact and second countable, and \(\mu\) and the centralizer measure of `o` are regular. Kottwitz's
orbit formula `unitOrbitFormula_of_compatible` reduces integrability to the finiteness of the
contributing double cosets.
