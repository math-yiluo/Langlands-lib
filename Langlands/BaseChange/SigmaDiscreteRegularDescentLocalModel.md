# Regular σ-descent from an isomorphic local model

This module proves that the conclusion of
`Langlands.BaseChange.SigmaDiscreteRegularDescentStatement` for a triple
\((F, E, \sigma)\) follows from a regular σ₀-lift on an isomorphic model
\((F_0, E_0, \sigma_0)\). The model is related to \((F, E, \sigma)\) by
ring isomorphisms that are homeomorphisms.

## Setting

\(F\) and \(F_0\) are nonarchimedean local fields, and \(E\), \(E_0\) are
commutative topological algebras over them. Let
\(a : F_0 \simeq F\) and \(b : E_0 \simeq E\) be ring isomorphisms that are
homeomorphisms in both directions and are compatible with the structure
maps: \(b(x) = a(x)\) for \(x \in F_0\). Suppose \(b\) carries \(\sigma_0\)
to \(\sigma\): \(b \circ \sigma_0 = \sigma \circ b\). Write \(\kappa_b\) for the
entrywise isomorphism `generalLinearRingEquiv b` of
\(\mathrm{GL}_n(E_0)\) onto \(\mathrm{GL}_n(E)\).

## Results

- `compGeneralLinearRingEquivSymmEquiv b hb hb' ρ`: pulling a
  representation \(\rho\) of \(\mathrm{GL}_n(E)\) back along \(\kappa_b\) and
  then along \(\kappa_{b^{-1}}\) gives \(\rho\) again. The equivalence has
  the identity as underlying linear map.
- `exists_isRegularSigmaLift_of_ringEquiv`: let \(\rho\) be an irreducible
  admissible representation of \(\mathrm{GL}_n(E)\) on \(W\), let \(A\) be a
  σ-intertwiner of \(\rho\), and assume that \(F \to E\) is continuous.
  Suppose an irreducible square-integrable representation \(\pi_0\) of
  \(\mathrm{GL}_n(F_0)\) on \(V_0\) satisfies
  `IsRegularSigmaLift σ₀ l π₀ hπ₀ (ρ ∘ κ_b) hρ₀ A₀ c₀` for some
  σ₀-intertwiner \(A_0\) of \(\rho \circ \kappa_b\) and some constant
  \(c_0\), that is, the pullback \(\rho \circ \kappa_b\), with \(A_0\), is a
  regular σ₀-lift of \(\pi_0\). Then there are an irreducible admissible
  square-integrable representation \(\pi\) of \(\mathrm{GL}_n(F)\) on a
  space in `Type (max uV₀ uV)`, for any universe `uV`, and a constant
  \(c\) with `IsRegularSigmaLift σ l π hπ ρ hρ A c`: \(\rho\), with the
  prescribed \(A\), is a regular σ-lift of \(\pi\). When \(V_0\) lies in
  `Type 0`, as for the local component used in
  `Langlands.BaseChange.SigmaDiscreteRegularDescentReduction`, the carrier
  universe `Type (max 0 uV) = Type uV` is arbitrary.

## Proof

The representation \(\pi\) is the universe lift (`universeLiftRepresentation`)
of \(\pi_0 \circ \kappa_{a^{-1}}\). The proof has four steps.

1. `IsRegularSigmaLift.pullbackRingEquiv` along the inverse pair
   \((a^{-1}, b^{-1})\) pulls the given identity back: the twice-pulled-back
   upper representation \((\rho \circ \kappa_b) \circ \kappa_{b^{-1}}\) of
   \(\mathrm{GL}_n(E)\) and the pulled-back lower representation
   \(\pi_0 \circ \kappa_{a^{-1}}\) of \(\mathrm{GL}_n(F)\) satisfy the
   regular σ-lift identity, so the former is a regular σ-lift of the
   latter, with the same constant \(c_0\). Continuity of \(F_0 \to E_0\)
   follows from continuity of \(F \to E\), \(a\) and \(b^{-1}\).
2. `IsRegularSigmaLift.transport` moves this identity along
   `universeLiftEquiv` on the lower side and
   `compGeneralLinearRingEquivSymmEquiv` on the upper side, so that
   \(\rho\) itself is a regular σ-lift of the universe lift of
   \(\pi_0 \circ \kappa_{a^{-1}}\).
3. `IsRegularSigmaLift.exists_of_isIrreducible` replaces the transported
   intertwiner by the prescribed \(A\), using the irreducibility of
   \(\rho\).
4. Irreducibility, admissibility and square-integrability pass to \(\pi\)
   through the pullback along \(\kappa_{a^{-1}}\)
   (`isIrreducible_comp_continuousMulEquiv_iff`,
   `isAdmissible_comp_continuousMulEquiv`,
   `isSquareIntegrable_comp_continuousMulEquiv`) and through the universe
   lift (`isIrreducible_universeLift_iff`, `isAdmissible_universeLift_iff`,
   `isSquareIntegrable_iff_of_equiv`).

## Origin

Arthur–Clozel (1989), Ch. 1, §6.3, identify the local field \(F\) with a
completion of a number field and \(E\) with the corresponding completion
of a cyclic extension of number fields. Henniart–Lemaire (2011), II.6.1,
make the analogous construction with global function fields in positive
characteristic, and use it in II.6.16–II.6.17. This module is the formal
version of that identification for the regular σ-lift, in the
number-field form used by
`Langlands.BaseChange.SigmaDiscreteRegularDescentReduction`. It is an
internal change of coefficients.
