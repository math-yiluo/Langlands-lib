# The geometric coefficient comparison on Hecke tests

Arthur, *A stable trace formula III. Proof of the main theorems*, §9,
pp. 129–131, obtains the unipotent comparison from (9.3) and (9.4) with
$V=S$. `HeckeCoefficientComparisonStatement` specifies this passage for
`GeometricTests.hecke` when $S$ contains all archimedean places and at
least one finite place $q$. The finite place is used to localize without
changing finiteness under the compact group at infinity. No place is added.

## Statement

The data include the central torus and character, inclusion of its local
product in the height domains, the compact groups at infinity, the global
centre, a distribution basis $D$ and the coefficient families $C$ of STF I
§7. Assume $\zeta$ is trivial on the bounded subgroups outside $S$. If $G$
is quasi-split, use `RegularNormalization` for compatible orbital integrals
and `RegularStableBasis` for the inclusion of a stable basis in the extended
basis. These analytic conventions are detailed in `OrbitalNormalizations`.

Take the unit of the empty unramified product and sum over the quotient
of rational central elements bounded outside $S$ by the kernel modulo the
torus. Write $E_z$ for the difference of the endoscopic and ordinary
translated unipotent forms and $B_z$ for the translated residual form of
STF III §2. The first assertions are pointwise finite support in $z$ and
linear independence of the individual translated evaluations. The families
and test subspaces are

| Evaluations at $f_z$ | Indices besides $z$ | Tests |
|---|---|---|
| Invariant basis | $\Gamma^{\mathcal E}_{\rm unip}$ | Admissible |
| Extended basis for quasi-split $G$ | $\Delta^{\mathcal E}_{\rm unip}\setminus\Delta_{\rm unip}$ | Admissible and stably null |

For `EllipticInputs`, assume $\sum_z E_z(f)=0$ on the first test space and,
when $G$ is quasi-split, $\sum_z B_z(f)=0$ on the second. The conclusion is
`C.UnipotentComparison`. For any central Jordan decomposition satisfying
`InvariantDescent` and, in the quasi-split case, `StableDescent`, one also
obtains `C.EllipticComparison` on the admissible indices. See
`UnipotentComparison` for the precise STF II inputs. The two vanishing
identities are premises here. Deriving them from the trace formula and
induction is separate, and the implication uses no further instance of
STF III (1.2)–(1.5).

## Assembly lemma

`heckeCoefficientComparison_of` proves this statement from three inputs.
`CentralCharacterConventionStatement` gives triviality on the torus kernel
so the action on tests is independent of representatives. The Hecke space
has compact support modulo the torus, is invariant under central translation
and admits the stable clopen cutoffs at $q$. This supplies the test space
hypotheses of `UnipotentCoefficientExtractionStatement`, which includes
extraction from the pointwise finite sums.

For the quasi-split assertions, `RegularOrbitTranslationStatement` provides
the geometric reindexing of ordinary orbits. The common normalization of
measures then gives `CompatibleOrbitalTranslation`. The kernel equality and
`classTranslate_mem_stablyNull` give preservation of stable nullity.
`stableOrbitalKernels_of_regular` and `RegularNormalization.stableSpan`
supply the kernel and span properties in extraction. Applying the two
coefficient implications and `UnipotentComparison.ellipticComparison`
finishes the assembly. This lemma leaves its three stated inputs separate.
