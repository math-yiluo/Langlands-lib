# Proper terms on the induced Hilbert spaces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`), use the composite
\[
 \rho_P(f)\,M_{P\mid u.P}(0)\,\gamma_\omega
\]
in the discrete contribution of a proper pair $(M,u)$. `ProperFamily.terms` constructs the `ProperTerms` on which to evaluate this formula at fixed infinitesimal character and away Hecke data. The construction uses the normalized induced models of `Langlands.TraceFormula.TwistedDiscrete.ProperLevi`.

## Indexing and geometry

`ProperFamily D B κ` takes one inducing parabolic $P$ with Levi $M$ per index in $\kappa$. `proper` excludes the full rational image. `covers` requires every proper rational Levi image of the indicated kind to be conjugate under the diagonal $G(F)$ to exactly one indexed image. Uniqueness here concerns the index, allowing many conjugating elements. `Pair` adjoins a regular twisted normalizer class to each index. For its chosen representative $u=d\theta$, the family includes a second inducing parabolic $Q$, transport by $\operatorname{Ad}(d)\theta$ and the equality identifying its unipotent radical with the transported radical. These data model $Q=u.P$.

The family also carries the geometric twist condition, continuity and rational triviality of $\omega$, and the norm-one and $\omega$-triviality conditions on $M(F)U_P(\mathbb A)$. This module assumes the geometric family. It does not assert existence of such a family or finiteness of the indices.

## Construction and normalization

`ProperInputs` groups four propositions used to obtain the operators.

* `LeviHeightActionStatement` converts properness of the rational image into the properness required for the Levi data.
* `InducedRealizationStatement` supplies the right action and its section realization. `groupP_eq` identifies the left subgroup with the parabolic quotient subgroup. `source` makes one choice per Levi, independent of the regular class, including when there is no regular class.
* `InducedTransferStatement` supplies `target` on the transported subgroup and a unitary `transfer` between the two chosen realizations. For $\gamma=a\theta$ the defining evaluation on forms is
  \[
    (\gamma_\omega\phi)(g)=\omega(y)\phi(y),\qquad
    y=\theta^{-1}(d^{-1}ga).
  \]
  The character $\xi$ in `B` twists the normalized right actions on both models. The half-modulus belongs to the normalized sections. On the canonical split centre `transform` derives $\xi(d\theta(z)d^{-1})=\xi(z)\omega(z)$ from the central relation in `B`.
* `StandardTermsStatement` supplies the unitary return operators intertwining the twisted right actions. `terms_standard` gives `IsStandardAtZero` for each return map, tying it to the continued global standard intertwiner $M_{P\mid Q}(0)$.

`data` uses `NormalizedDiscrete.Label.parts` on the source action `characterTwist (R.source h l).ρ B.ξ`. Thus the selected parts test $\nu$, the outside level determined by $L,V$ and $c$ on the away group. `selected_terms` checks by definitional equality that applying `NormalizedDiscrete.selected` leaves the constructed terms unchanged. The assembly uses `Measure.haar` on $G(\mathbb A)$. Integration against the normalized test and the Levi coefficients enter when evaluating the remainder. No finite-dimensionality of the selected span or trace-class assertion enters this construction.
