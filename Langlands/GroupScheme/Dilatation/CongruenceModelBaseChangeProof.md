# Integral points of a congruence model after flat local base change: proof

The theorem `congruenceModelBaseChangeIntegralPoints` proves
`Langlands.GroupScheme.IntegralModel.CongruenceModelBaseChangeIntegralPointsStatement`
of `Langlands.GroupScheme.Dilatation.CongruenceModelBaseChangeStatement`, in an
arbitrary universe `u`. The file also proves its specialization
`baseChangeUnramified_congruenceModel_integralPoints` to the maximal unramified
extension of a nonarchimedean local field.

## Results

- `baseChange_congruenceModel_integralPoints`: let \(R\) be a discrete valuation
  ring with fraction field \(K\), let \(A\) be a local domain with fraction field
  \(L\), with the commuting coefficient square used by `IntegralModel.baseChange`,
  and let \(R\to A\) be local and flat with
  `(IsLocalRing.maximalIdeal R).map (algebraMap R A) = IsLocalRing.maximalIdeal A`.
  For every integral model `M` of a \(K\)-group scheme \(G\), every irreducible
  `ϖ : R` and every `n : ℕ+`,
  `((M.congruenceModel hϖ n).baseChange A L).integralPoints =
  (M.baseChange A L).congruenceSubgroupAt n`
  inside the \(L\)-points of \(G_L\).
- `congruenceModelBaseChangeIntegralPoints`: the same assertion, with type exactly
  `CongruenceModelBaseChangeIntegralPointsStatement.{u}`.
- `baseChangeUnramified_congruenceModel_integralPoints`: for a nonarchimedean
  local field \(F\) (of either characteristic), an integral model `M` over
  `𝒪[F]`, an irreducible `ϖ : 𝒪[F]` and `n : ℕ+`,
  `(M.congruenceModel hϖ n).baseChangeUnramified.integralPoints =
  M.baseChangeUnramified.congruenceSubgroupAt n`. Here `baseChangeUnramified` is
  `IntegralModel.baseChange` to the integers `fixedFieldIntegers F` of the
  inertia fixed field `inertiaFixedField F` in the separable closure of \(F\).

No smoothness, Henselian or characteristic hypothesis is used.

## The proof

**The reduction square.** The private lemma `congruenceBaseMap_isPullback` shows
that the square of spectra
\[
\begin{array}{ccc}
\operatorname{Spec}(A/\mathfrak m_A^n) & \longrightarrow &
  \operatorname{Spec}(R/\mathfrak m_R^n)\\
\downarrow & & \downarrow\\
\operatorname{Spec}A & \longrightarrow & \operatorname{Spec}R
\end{array}
\]
is a pullback, the top map being induced by `congruenceRingMap`. With
\(J=\mathfrak m_R^n\), Mathlib's `Ideal.map_pow` and the hypothesis give
\(JA=(\mathfrak m_RA)^n=\mathfrak m_A^n\). The ring square formed by
\(R\to R/J\), \(R\to A\) and \(A\to A/JA\) is a pushout
(`Langlands.AlgebraicGeometry.isPushout_quotient_map`), and
`isPullback_SpecMap_of_isPushout` turns it into a pullback of spectra.

**Comparison of the two reductions.** Let \(X\) be a group scheme over \(R\) and
\(X_A\) its base change to \(A\). The base-point equivalence
`baseChangeBasePointsEquiv` identifies \(A\)-sections of \(X_A\) with morphisms
from \(\operatorname{Spec}A\) to \(X\) over \(R\). The private lemma
`reductionAt_baseChange_eq_iff` shows that two \(A\)-sections \(z,w\) of \(X_A\)
have the same restriction to \(\operatorname{Spec}(A/\mathfrak m_A^n)\) exactly
when the corresponding \(A\)-points of \(X\) have the same pullback along
\(\operatorname{Spec}(R/\mathfrak m_R^n)\to\operatorname{Spec}R\). By
`baseChangeSectionHom_eq_iff` and the auxiliary lemma `pullback_map_eq_iff`, both
conditions are equalities of morphisms into \(X\) out of the two sources of the
pullback square above. These sources are identified by the isomorphism of the
square with the actual pullback, and the equality of the second components
follows from the fact that \(z\) and \(w\) are sections over \(A\).

**The two inclusions.** Write \(M_n\) for `M.congruenceModel hϖ n`, \(p\) for its
structural homomorphism `congruenceModelHom` into \(M\), and \(p_A\) for its
base change `Hom.baseChangeCoefficients`. The test object
\(\operatorname{Spec}A\) over \(\operatorname{Spec}R\) is affine, and flat because
\(A\) is a flat \(R\)-module. Applied with \(w=1\), the comparison lemma shows
that an \(A\)-section \(z\) of \(M_A\) lies in the level-\(n\) congruence kernel
of `M.baseChange A L` exactly when the corresponding \(A\)-point of \(M\)
satisfies the reduction test `congruenceTestReduction n` on
\(\operatorname{Spec}A\). By `congruenceModel_lift_iff`, this test holds exactly
when that \(A\)-point has a unique lift through \(p\) to \(M_n\).

- Given an \(A\)-section \(z\) of \((M_n)_A\), the corresponding \(A\)-point of
  \(M_n\) is a lift of the \(A\)-point of \(M\) corresponding to \(p_A(z)\) (by
  `baseChangeBasePointsEquiv_comp`). It is the unique lift, because composition
  with the affine dilatation homomorphism is injective on flat affine tests
  (`Dilatation.affineDilatationHom_injective`). Hence \(p_A(z)\) lies in the
  congruence kernel of \(M_A\).
- Given \(z\) in the congruence kernel of \(M_A\), the lift of its \(A\)-point
  to \(M_n\) corresponds to an \(A\)-section of \((M_n)_A\), whose image under
  \(p_A\) is \(z\) since the base-point equivalence is injective.

In both directions the two generic points agree by
`Hom.integralPointMap_naturality` for \(p_A\), because \(p\) extends the identity
of \(G\), so \(p_A\) extends the identity of \(G_L\).

**The unramified specialization.** The algebra structure of `fixedFieldIntegers F`
over `𝒪[F]` is the one used by `baseChangeUnramified`. Its map is local by
`integerToFixedField_isLocalHom` and flat by `valuationInteger_flat`, an extension
of valuation rings being torsion free over a Bézout domain. The maximal-ideal
hypothesis follows from `Irreducible.maximalIdeal_eq`, which writes
\(\mathfrak m_F=(\varpi)\), and from
`UnramifiedCompletion.maximalIdeal_before_eq_span_uniformizer`, which shows that
the image of \(\varpi\) generates the maximal ideal of `fixedFieldIntegers F`.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma
A.5.13(3) and Remark A.5.14, printed pp. 636–637 (PDF pp. 667–668), source
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`. Lemma
A.5.13(3) with \(m=0\) and Remark A.5.14 describe the points of the congruence
group scheme \(\mathcal G_n\) on a flat \(\mathfrak o\)-algebra \(\mathcal R\) as
the kernel of \(\mathcal G(\mathcal R)\to\mathcal G(\mathcal R/\mathfrak m^n\mathcal R)\).
The Library's flat test criterion `congruenceModel_lift_iff` plays the role of
this description, and the hypothesis \(\mathfrak m_RA=\mathfrak m_A\) rewrites
the reduction ideal \(\mathfrak m_R^nA\) as \(\mathfrak m_A^n\). The corrections
of 1 November 2024 (`kaletha-prasad-2024-corrections`) leave these statements
unchanged.
