# Compact Iwasawa factorization for an idempotent parabolic: proof

The module `Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicIwasawaProof`
proves `Langlands.HarmonicAnalysis.IdempotentParabolicIwasawaStatement.{u, v}` (module
`IdempotentParabolicIwasawaStatement`) as the theorem
`Langlands.HarmonicAnalysis.idempotentParabolicIwasawa`, for independent universes `u` of the
field and `v` of the algebra. For a characteristic-zero nonarchimedean local field \(F\), a
finite-dimensional semisimple \(F\)-algebra \(A\) with its \(F\)-module topology and an
idempotent \(e\in A\), it gives a compact open subgroup \(K\) of \(A^\times\) such that every
\(g\in A^\times\) is \(g=pk\) with \(k\in K\) and \(p\) in `parabolicUnits F he`, the units
with \((1-e)pe=0\).

No hypothesis is placed on the shape of \(A\) or of \(e\): \(A\) may have several simple
factors, their division algebras may be noncommutative or have centre larger than \(F\), and
\(e\) may be central, \(0\) or \(1\).

## Proof

1. **A norm on \(F\).** `Langlands.LocalGalois.localNormedField` makes \(F\) a nontrivially
   normed field whose topology is the given one (`localNormedField_topology` holds by `rfl`);
   it is complete (`localNormedField_complete`) and ultrametric
   (`localNormedField_ultrametric`).
2. **Wedderburn–Artin.** Mathlib's
   `IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite` gives an \(F\)-algebra
   isomorphism \(\varphi : A \cong \prod_{i<n} B_i\), \(B_i = M_{d_i}(D_i)\), with
   finite-dimensional division \(F\)-algebras \(D_i\) in the universe of \(A\). Each \(D_i\)
   carries its module topology, so it is a topological ring, and \(B_i\), viewed as
   `Fin d_i → Fin d_i → D_i`, carries its module topology. As \(\varphi\) and \(\varphi^{-1}\)
   are \(F\)-linear, both are continuous (`IsModuleTopology.continuous_of_linearMap`), and
   `Units.mapContinuousMulEquiv` followed by `ContinuousMulEquiv.piUnits` gives an isomorphism
   of topological groups \(E : A^\times \cong \prod_i B_i^\times\) with
   \(E(g)_i = \varphi(g)_i\).
3. **The matrix factors.** Fix \(i\). The image \(e_i=\varphi(e)_i\) is an idempotent of
   \(B_i\), and \(D_i\) is Hausdorff
   (`Langlands.Shimura.LocalDivision.t2Space_of_isModuleTopology`). The integer ring
   `Langlands.Shimura.LocalDivision.integerRing F (D i)` is the closed unit ball of the
   multiplicative absolute value `Langlands.CentralDivision.regularAbsoluteValue F (D i)`
   (`mem_integerRing`); it is compact and open (`isCompact_integerRing`,
   `isOpen_integerRing`). These hold for every finite-dimensional division algebra over \(F\).
   `Langlands.GeneralLinearGroup.divisionMatrixParabolicIwasawa` (module
   `Langlands.Group.GL.DivisionMatrixParabolicIwasawa`) then gives a compact open subgroup
   \(K_i\) of \(B_i^\times\) such that every unit of \(B_i\) is \(p_i k_i\) with
   \((1-e_i)p_ie_i=0\) and \(k_i\in K_i\).
4. **The compact open subgroup.** The product \(L=\prod_i K_i\) (`Subgroup.pi`) is open in the
   finite product \(\prod_i B_i^\times\) (`isOpen_set_pi`) and compact (`isCompact_univ_pi`).
   Its preimage \(K=E^{-1}(L)\) is an open subgroup of \(A^\times\), compact because \(E\) is a
   homeomorphism.
5. **The factorization.** For \(g\in A^\times\) factor each coordinate
   \(E(g)_i=p_ik_i\) as in step 3, and put \(p=E^{-1}((p_i)_i)\) and \(k=E^{-1}((k_i)_i)\).
   Then \(k\in K\). The \(i\)-th coordinate of \(\varphi((1-e)pe)\) is
   \((1-e_i)p_ie_i=0\), so \((1-e)pe=0\) by injectivity of \(\varphi\), and \(p\) lies in
   `parabolicUnits F he` by `mem_parabolicUnits_iff_of_finite`. Finally \(E(g)=E(p)E(k)\)
   coordinatewise, so \(g=pk\) by injectivity of \(E\).

## Source

The statement and its source, Harish-Chandra, *Admissible invariant distributions on
reductive \(p\)-adic groups*, University Lecture Series 16, 1999, §1.2, printed p. 7, are
described in the Markdown of `IdempotentParabolicIwasawaStatement`. The proof above reduces
to the matrix case through the Wedderburn–Artin theorem; the matrix case is the column
elimination over the integer ring of a division algebra described in the Markdown of
`DivisionMatrixParabolicIwasawa` and `DivisionMatrixIwasawa`.
