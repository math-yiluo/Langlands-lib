# Henniart's Théorème 2.4 for weakly associated cuspidal representations

Module `Langlands.Automorphic.AssociatedSupercuspidalInductionProof`.

## Statement proved

`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.associatedSupercuspidalInduction`
proves
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedSupercuspidalInductionStatement.{u, uV, uP, uQ}`
(module `Langlands.Automorphic.AssociatedFactorStatement`). The theorem has exactly the
statement's type. Its four universe parameters are arbitrary and independent: `u` for the
number fields, `uV` for the carrier of the Weil representation, `uP` for the weak
association witness and `uQ` for the spectral presentations. The theorem adds no hypothesis.
[Target statement](AssociatedFactorStatement.md)

The statement is Henniart (2000), Théorème 2.4. Fix an arithmetic class family `c`, a Galois
extension `E/F` of number fields with `[CompactSpace (AdeleQuotient F)]`, an irreducible
unitary finite-dimensional complex representation `S` of `RelativeWeilGroup c F E`, and a
cuspidal realization `T` of `GL_(r+1)` over `F` with unitary central character and
`IsWeaklyAssociatedClass.{u, uV, uP} S T.isoClass`. Then for every spectral presentation `P`
of `T`, every finite place `v` and every irreducible admissible local component of `P` at
`v`, there are a block shape `B` of `r + 1` and supercuspidal representations `σ i` of
`GL_(B.size i)(F_v)`, each unitarizable, such that the original action of the local component
is equivalent to the entire normalized upper-block product induction of the `σ i`. The
topology on `F_v` is the canonical p-adic topology.

## Proof

Fix `c`, `E/F`, `S`, `T`, the presentation `P` and the place `v` with the irreducibility
and admissibility proofs of the local component.

1. **Actual cuspidal dual.** `cuspidalUnitaryContragredientExistence` gives a cuspidal
   realization `Td` that is the contragredient of `T`.
   `cuspidalContragredientPresentationExistence.{u, uQ, uQ}` gives a spectral presentation
   `Pd` of `Td`, in the same universe `uQ` as `P`, whose local components are irreducible
   and admissible at every finite place, in particular at `v`.
2. **Local smooth dual.** `cuspidalContragredientLocalCompatibility`, applied to `P`, `Pd`
   and `v`, gives an equivalence between the local component of `Pd` and the whole smooth
   dual of the local component of `P`. Its inverse witnesses
   `Correspondence.IsSmoothDual` for the two local classes.
3. **Self-pair gamma match.** `exists_localWeilData` gives a place `w` of `E` above `v`, a
   reciprocity candidate `e` and a local relative Weil map `ι` with
   `IsLocalRelativeWeilMap v w.1 e ι`. `exists_localSystem.{u, uV}` gives a local-constant
   system `(eC, ε, hε)` of `F_v` with `ε` in universe `uV`. The standard global additive
   character `standardGlobalAdditiveCharacter F` is trivial on `F`, and
   `standardFiniteAdditiveComponent F v` is its canonical component at `v`.
   `associatedSelfPairGammaMatch_of_actual_contragredient` applies the gamma comparison
   `associatedGamma.{u, uV, uP, uQ, uV}` (Henniart 2000, Théorème 2.3) to the pair `(S, T)`
   and `(S^∨, Td)`. The class form of `associatedContragredient` transfers weak association
   from `(S, T)` to `(S^∨, Td)`. The result is `IsPairGammaMatch` for the local components of
   `P` and `Pd` at `v` and the local Weil classes `localPairClass S ι` and
   `localPairClass S.dual ι`: a self-dual measure exists, and for every such measure one
   rational function is both pair gamma factors.
4. **Local rigidity.** `localComponent_unitarySupercuspidalProduct_of_selfPairMatch` takes
   the smooth-dual relation of step 2 and the gamma match of step 3. It uses the published
   local genericity and unitarizability of a cuspidal component with unitary central
   character. Its four local prerequisites are supplied by the proved theorems
   `genericLanglandsPairEpsilonFactorComparison`, `unitaryGenericExhaustion` at
   `padicField v` with its canonical topology, `segmentHeadLFactor` and
   `supercuspidalEqualRankLFactor`. Its conclusion is exactly the body of the target
   statement for `P` and `v`.

The heartbeat limit is raised to 1,000,000 for this theorem only, for elaboration of the
long application in step 3.

## Source correspondence

Guy Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un corps
p-adique*, Invent. Math. 139 (2000), 439–455: Théorème 2.4, printed p. 445, and
Appendix A.1–A.3, printed pp. 453–454. The retained source is
`henniart-2000-simple-proof`, SHA-256
`be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.

Appendix A.1 applies Théorème 2.3 to the pair formed by `Π` and its contragredient, weakly
associated with `S` and `S^∨`. The formal proof makes this specialization on actual cuspidal
presentations in steps 1–3, using the proved Théorème 2.3, `associatedGamma`.

Appendix A.2–A.3 combine the classification of unitary generic representations with the
real poles of the pair L-factor. The local rigidity theorem of step 4 implements this
argument with a corrected pole count; the printed A.3 claim that `r + 2σ` is the largest
positive pole fails for a centered Steinberg block. The least pole of the original factor is
`-r - 2σ`, where `r` is the maximum segment length minus one and `σ` is the largest real
exponent among segments of that length. All real poles of the dual pair L-factor are
strictly below 1, so after the reflection `s ↦ 1 - s` they lie strictly above zero. The
epsilon monomial has no zero or pole, so the gamma factor vanishes at `-r - 2σ`. The unitary
Weil-side self-pair gamma factor permits a real zero only at zero, which forces `r = σ = 0`:
all segments have length one and all exponents vanish.
[Source audit, §3.2](../../notes/henniart/audit.md#32-the-appendix-needs-a-corrected-pole-argument)
