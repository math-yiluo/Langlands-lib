# Descended minimal congruent model comparisons

Let \(F\) be a nonarchimedean local field with integers \(\mathfrak o = \mathcal O[F]\), let
\(K\) be its maximal unramified extension inside a separable closure (`inertiaFixedField F`)
with integers \(\mathcal O\) (`fixedFieldIntegers F`), and let \(S\) be an \(F\)-torus whose
scalar extension \(T = S_K\) (`torusUnramifiedBaseChange F S`) has affine underlying scheme.
For \(r \ge 0\), `minimalCongruentPoints F T hT r` is the minimal congruent filtration
subgroup \(T(K)^{\mathrm{mc}}_r\).

## Declarations

- `torusModelHomUnramified` sends a homomorphism \(\varphi : \mathcal N \to \mathcal M\) of
  integral models of \(S\) over \(\mathfrak o\), lying over the identity of \(S\), to the
  homomorphism \(\mathcal N_{\mathcal O} \to \mathcal M_{\mathcal O}\) of the models with
  coefficients extended to \(\mathcal O\) (`baseChangeUnramified`). It extends the
  coefficients of \(\varphi\) and identifies its generic map with the identity of \(T\),
  using that base change preserves identities.
- `exists_descendedMinimalCongruentComparison` takes as hypotheses the corrected unramified
  descent assertion `MinimalCongruentUnramifiedDescentStatement` (Kaletha–Prasad, corrected
  Remark B.10.15) and Proposition B.10.15 in the form `MinimalCongruentKernelImageStatement`.
  For depths \(r < s\) it gives smooth integral models \(\mathcal M\), \(\mathcal N\) of
  \(S\) over \(\mathfrak o\) and a homomorphism \(\varphi : \mathcal N \to \mathcal M\) over
  the identity of \(S\) such that
  - \(\mathcal M_{\mathcal O}(\mathcal O) = T(K)^{\mathrm{mc}}_r\) and
    \(\mathcal N_{\mathcal O}(\mathcal O) = T(K)^{\mathrm{mc}}_s\);
  - the special fibres of \(\mathcal M_{\mathcal O}\) and \(\mathcal N_{\mathcal O}\) have
    connected underlying spaces;
  - the full scheme-theoretic kernel of the special-fibre map of
    `torusModelHomUnramified F S φ` is smooth over the residue field of \(\mathcal O\).
- `exists_descendedMinimalCongruentComparison'` is the same conclusion without hypotheses:
  the two statements are supplied by their proofs `minimalCongruentUnramifiedDescentStatement`
  and `minimalCongruentKernelImage`.

## Proof

The descent assertion, applied to the minimal congruent models `minimalCongruentModel` at
depths \(r\) and \(s\), gives smooth models \(\mathcal M\), \(\mathcal N\) over \(\mathfrak o\)
and isomorphisms \(\mathcal M_{\mathcal O} \cong \mathcal M^{\mathrm{mc}}_r\),
\(\mathcal N_{\mathcal O} \cong \mathcal M^{\mathrm{mc}}_s\) over the identity of \(T\); these
transport the integral points. Since the minimal congruent filtration is decreasing,
\(\mathcal N_{\mathcal O}(\mathcal O) \subseteq \mathcal M_{\mathcal O}(\mathcal O)\), and the
extension of homomorphisms through maximal-unramified integral points
(`nonempty_hom_of_unramified_le` with `unramifiedSmoothHomExtension`, the form of
Corollary 2.10.10 used here) extends the identity of \(S\) to \(\varphi\).

The minimal congruent models have geometrically connected, hence connected, special fibres,
and the special-fibre isomorphisms of the two descent isomorphisms transport connectedness.
By rigidity on the generic fibre, the descent isomorphisms form a commuting square of model
homomorphisms with `torusModelHomUnramified F S φ` and `minimalCongruentModelHom`; its
special-fibre square identifies the two special-fibre kernels
(`IntegralModel.Iso.specialFibreKernel_properties`), so the smoothness of Proposition B.10.15
for `minimalCongruentModelHom` transfers.

## Sources

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023): Corollary 2.10.10
(printed p. 124), Proposition B.10.15 (printed pp. 693–694); the comparison prepares
Proposition B.10.17 (printed p. 695). Kaletha and Prasad, *Corrections and additions*
(version of 1 November 2024), p. 50: Remark B.10.15 (Galois stability and descent).
