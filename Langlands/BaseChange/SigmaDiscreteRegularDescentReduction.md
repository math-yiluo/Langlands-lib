# Reduction of the regular σ-descent to two global statements and a local criterion

This module proves that
`Langlands.BaseChange.SigmaDiscreteRegularDescentStatement`, at all of its
universe parameters, follows from three statements of the Library, two
global statements and a local criterion:

- `Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationStatement`
  (a σ-discrete series of \(\mathrm{GL}_{r+1}(K_v \otimes_K L)\) is the
  local component of a Galois-stable cuspidal automorphic representation of
  \(\mathrm{GL}_{r+1}(\mathbb{A}_L)\) that is supercuspidal above two
  auxiliary split places);
- `Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityStatement`
  (such a cuspidal representation is a weak base change of a cuspidal
  representation of \(\mathrm{GL}_{r+1}(\mathbb{A}_K)\), and the local
  components at \(v\) satisfy the trace identity on regular concordant test
  functions);
- `Langlands.BaseChange.RegularSigmaLiftSquareIntegrableStatement`
  (an admissible, generic and unitarizable representation \(\pi\) of
  \(\mathrm{GL}_{r+1}(F)\) of which a σ-discrete series of
  \(\mathrm{GL}_{r+1}(E)\) is a regular σ-lift, that is, which satisfies
  `IsRegularSigmaLift` with that σ-discrete series, is square-integrable).

The module proves none of these three statements; they are hypotheses of
its theorems.

## Results

- `exists_isRegularSigmaLift_succ_of_globalization hD2 hD3 hSq hσ hρ hD A`:
  in positive rank \(n = r + 1\), for a nonarchimedean local field \(F\) of
  characteristic zero, a cyclic field extension \(E/F\) with generator
  \(\sigma\) of order \(l\), an admissible σ-discrete series \(\rho\) of
  \(\mathrm{GL}_{r+1}(E)\) on \(W\) and a σ-intertwiner \(A\) of \(\rho\),
  there are an irreducible admissible square-integrable representation
  \(\pi\) of \(\mathrm{GL}_{r+1}(F)\) and a constant \(c\) with
  `IsRegularSigmaLift σ l π hπ ρ hρ A c`. The hypotheses are used at the
  universes `SigmaDiscreteTwistedGlobalizationStatement.{0, 0, uW, 0}`,
  `CyclicStableCuspidalDescentTraceIdentityStatement.{0, 0, 0, 0}` and
  `RegularSigmaLiftSquareIntegrableStatement.{0, 0, 0, uW}`, where `uW` is
  the universe of \(W\); the space of \(\pi\) may lie in any universe `uV`.
- `sigmaDiscreteRegularDescentStatement_of_globalization hD2 hD3 hSq`: the
  same three hypotheses imply
  `SigmaDiscreteRegularDescentStatement.{u, v, uV, uW}`. Rank zero is the
  theorem `exists_isRegularSigmaLift_zero` of the module
  `Langlands.BaseChange.SigmaDiscreteRegularDescentRankZero`, which needs no
  hypothesis; positive rank is the previous theorem.

## Proof in positive rank

1. **Globalization of the fields.** The Library theorem
   `Langlands.TraceFormula.cyclicFieldGlobalization` gives number fields
   \(K\) and \(L\), a cyclic extension \(L/K\) with generator \(\sigma_K\)
   of order \(l\) that splits at every infinite place, a finite place
   \(v_0\) of \(K\), ring isomorphisms
   \(\varphi : K_{v_0} \simeq F\) and
   \(\psi : K_{v_0} \otimes_K L \simeq E\) that are homeomorphisms,
   compatible with the structure maps and carrying
   \(\sigma_v = \mathrm{id} \otimes \sigma_K\) to \(\sigma\), and infinitely
   many split places. Three split places \(v_1, v_2, v_3\), distinct from
   each other and from \(v_0\), are chosen from these. Since
   \(K_{v_0} \otimes_K L\) is a field (through \(\psi\)), there is exactly
   one place \(w\) of \(L\) above \(v_0\)
   (`subsingleton_finitePlacesAbove_of_tensorField`).
2. **Pullback of \(\rho\).** With \(\kappa_\psi\) the entrywise isomorphism
   `generalLinearRingEquiv ψ`, the representation
   \(\rho_D = \rho \circ \kappa_\psi\) of
   \(\mathrm{GL}_{r+1}(K_{v_0} \otimes_K L)\) is a σ_v-discrete series
   (`IsSigmaDiscreteSeries.comp_generalLinearRingEquiv`).
3. **Twisted globalization.** The first hypothesis, at
   \((K, L, \sigma_K, v_0, w, v_1, v_2, v_3)\) and \(\rho_D\), gives a cuspidal
   realization \(T\) for \(L\) with presentation \(P\), unitary central
   character, Galois-stable, supercuspidal above \(v_1\) and \(v_2\), with
   irreducible admissible local component at \(w\), and an equivalence
   \(e\) of that local component, viewed as a representation
   \(\Pi_{v_0}\) of \(\mathrm{GL}_{r+1}(K_{v_0} \otimes_K L)\), with
   \(\rho_D\).
4. **Descent with trace identity.** The second hypothesis, applied to
   \(T\) and \(P\) with the places \(v_1, v_2\), gives a cuspidal
   realization \(S\) for \(K\) with presentation \(Q\), an irreducible
   admissible local component \(\pi_{v_0}\) of \(Q\) at \(v_0\), a
   σ_v-intertwiner \(A_0\) of \(\Pi_{v_0}\) and a constant \(c_0 \neq 0\)
   with the trace identity
   \(\operatorname{tr}(\Pi_{v_0}(\phi) \circ A_0) = c_0 \operatorname{tr}
   \pi_{v_0}(f)\) for all Haar measures on the two groups and all
   concordant test functions \(\phi\) on
   \(\mathrm{GL}_{r+1}(K_{v_0} \otimes_K L)\) and \(f\) on
   \(\mathrm{GL}_{r+1}(K_{v_0})\) such that \(\phi\) is supported in the
   σ_v-regular set, \(f\) is supported in the regular semisimple set, and
   \(\det g\) is a norm from \((K_{v_0} \otimes_K L)^\times\) whenever
   \(f(g) \neq 0\); the same nonzero constant \(c_0\) serves for every pair
   of Haar measures. This is the body of `IsRegularSigmaLift` for
   \(\pi_{v_0}\) and \(\Pi_{v_0}\): \(\Pi_{v_0}\) is a regular σ_v-lift of
   \(\pi_{v_0}\). `IsRegularSigmaLift.transport` moves it along \(e\):
   \(\rho_D\), with the intertwiner `A₀.transport e`, is a regular
   σ_v-lift of \(\pi_{v_0}\) with constant \(c_0\).
5. **Square-integrability.** The third hypothesis, at the local field
   \(K_{v_0}\) and the field \(K_{v_0} \otimes_K L\) (with the field
   structure transported through \(\psi\)), applied to the σ_v-discrete
   series \(\rho_D\), the intertwiner `A₀.transport e` and the regular
   lift identity of step 4, shows that the base representation
   \(\pi_{v_0}\) is square-integrable: \(\pi_{v_0}\) is generic
   (`CuspidalSpectralPresentation.exists_generic_at_completion`) and
   unitarizable (`cuspidalUnitaryLocalUnitarity`), and the extension
   \(K_{v_0} \otimes_K L / K_{v_0}\) is cyclic with generator \(\sigma_v\)
   (`IsCyclicAlgebra.scalarExtension`).
6. **Return to \(F\).** `exists_isRegularSigmaLift_of_ringEquiv` of the
   module `Langlands.BaseChange.SigmaDiscreteRegularDescentLocalModel`
   transports this identity along \((\varphi, \psi)\): it gives an
   irreducible admissible square-integrable representation \(\pi\) of
   \(\mathrm{GL}_{r+1}(F)\) and a constant \(c\) such that \(\rho\), with
   the prescribed intertwiner \(A\), is a regular σ-lift of \(\pi\) with
   constant \(c\).

The universes `0` in the hypotheses come from the number fields \(K\),
\(L\) of `cyclicFieldGlobalization`, which lie in `Type`, and from the
spaces of the global presentations, which the argument chooses in `Type`;
only \(W\) keeps its own universe.

## Origin

Henniart–Lemaire, *Changement de base et induction automorphe pour
\(\mathrm{GL}_n\) en caractéristique non nulle* (Mém. Soc. Math. Fr. 124,
2011), II.6.16–II.6.17, and Arthur–Clozel, *Simple algebras, base change,
and the advanced theory of the trace formula* (Ann. of Math. Stud. 120,
1989), Ch. 1, §6.3, prove the local descent by globalizing the σ-discrete
series, descending the global cuspidal representation, and reading the
local character identity off the simple trace formula; the
square-integrability of the descended local component comes from the
elliptic character argument of Henniart–Lemaire II.4.5 and II.4.8 and
Arthur–Clozel I, Lemmas 2.11–2.12. This module records that argument
with its inputs as hypotheses: the two global statements (twisted
globalization, and descent with a trace identity) and the local
square-integrability criterion. The splitting into rank zero and positive
rank and the transport between the local field and its global model are
formal steps of the Library.
