# Proof of the class formula for a cut term of quasicuspidal induction

`Langlands.Aubert.General.RationalPointFamily.GL.localFieldMatrixQuasicuspidalCutClass`
has type `LocalFieldMatrixQuasicuspidalCutClassStatement.{u, v}`, with no further
hypotheses. [Statement](LocalFieldMatrixQuasicuspidalCutClassStatement.md)
It covers every field `F` with `LocalFieldData F`, every positive rank `n` and
every pair of block shapes `B`, `C` of `n`. The representations have carrier
universe `max (u + 1) v`.

The module also proves the corollary
`localFieldMatrixQuasicuspidalCutConstituentSupport` on irreducible
constituents, described at the end of this page.

## Notation

`SmoothRep.FiniteLengthGrothendieckGroup.map` turns the normalized functors
into integer-linear maps of exact finite-length Grothendieck groups:

- `i_D` and `r_D`, from normalized parabolic induction and normalized Jacquet
  restriction along a block shape `D` of `n`, between the Levi subgroup of `D`
  and `GL_n(F)`;
- `i_{B,Q}` and `r_{B,Q}`, from normalized refined induction and normalized
  refined Jacquet restriction along a refinement `Q` of `B`, between
  `refinedLevi F B Q` and the Levi subgroup of `B`.

For a smooth finite-length representation `A` of the Levi subgroup of `B`,
write `[A]` for its class and `x = i_B [A]`. The theorem asserts
`i_C (r_C x) = m • x` for some natural number `m`, when `A` is quasicuspidal
(`CuspidalSupport.IsLeviQuasicuspidal B`): for every refinement `Q` of `B` with
`refinedParabolic F B Q ≠ ⊤`, the Jacquet coinvariants of `A` along
`refinedUnipotent F B Q` are a subsingleton.

## Witnesses

The exactness and finite-length witness `h` for all block shapes of `n`, which
the statement asks for, is `localFieldMatrixParabolicPreservation F T n`. The
refined witnesses `hb` for the refinements of `B` and `hc` for those of `C` are
`localFieldRefinedParabolicPreservation F T n B Q` and
`localFieldRefinedParabolicPreservation F T n C Q`, one refinement `Q` at a time.

## Proof

1. *Geometric class formula.* `localFieldMatrixGeometricGrothendieck F T n hn B C`
   gives refinements `S w` of `B` and `R w` of `C` for each minimal
   representative `w` in `MinimalRepresentatives B C`, with
   `sourceLevi F B C w = refinedLevi F B (S w)` and
   `sourceLevi F C B w⁻¹ = refinedLevi F C (R w)`, a number `k`, an enumeration
   `e : Fin k ≃ MinimalRepresentatives B C`, and for `A` the identity
   `[J_C (I_B A)] = Σ_j [P_j A]`. Here `P_j` is the smooth geometric piece
   `AllField.CuspidalSupport.geometricPieceSmoothFunctor` for the
   representative `e j`. By `map_ofRepresentation`, applied to `i_B` and then
   to `r_C`, the left side is `r_C x`.

2. *Induced pieces* (private `inducedPiece_quasicuspidal`). Fix a
   representative `w` with refinements `S`, `R`, and let `t` be
   `Geometric.refinedIntersectionTransportK0 F B C w S R`. Two theorems of
   `LocalFieldMatrixInductionCommutationProof` give
   `i_C [P A] = i_B (i_{B,S} (r_{B,S} [A]))`:
   `localFieldGeometricPieceClass_eq_refined` states
   `[P A] = i_{C,R} (t (r_{B,S} [A]))`, and
   `localFieldTransportedInductionClass_eq_source` states
   `i_C (i_{C,R} (t y)) = i_B (i_{B,S} y)` for every class `y`. The second
   combines induction in stages with Weyl invariance of induced classes
   (`localFieldMatrixInducedWeyl`).

3. *The refined term on a quasicuspidal object* (private
   `refinedTerm_quasicuspidal`). For a refinement `Q` of `B`,
   `i_{B,Q} (r_{B,Q} [A])` is `[A]` if `refinedParabolic F B Q = ⊤` and `0`
   otherwise.
   - If `refinedParabolic F B Q ≠ ⊤`, quasicuspidality makes the carrier of the
     normalized refined Jacquet module of `A` a subsingleton. Its class is `0`
     by `SmoothRep.IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton`,
     and `i_{B,Q}` is additive.
   - If `refinedParabolic F B Q = ⊤`, then `refinedLevi F B Q = ⊤`
     (`CuspidalSupport.refinedLevi_eq_top_of_refinedParabolic_eq_top`). The
     equivalence `AllField.CuspidalSupport.fullRefinedJacquetEquiv` identifies
     the normalized refined Jacquet module of `A` with the restriction of `A`
     to the full refined Levi subgroup: the refined unipotent subgroup is
     trivial and the inverse half modulus is `1`. The equivalence
     `AllField.CuspidalSupport.fullRefinedInductionEquiv` then identifies its
     normalized refined induction with `A`: the half modulus is `1` and
     induction from the whole group is evaluation at the identity. The
     private `fullRefinementInductionJacquetIso` composes the two into an
     isomorphism, which gives equal classes (`ofObject_eq_of_iso`).

4. *Summation.* Let `f j` be `1` if `refinedParabolic F B (S (e j)) = ⊤` and
   `0` otherwise. Steps 1–3 and the additivity of `i_C` give
   `i_C (r_C x) = Σ_j i_C [P_j A] = Σ_j f j • x = (Σ_j f j) • x`. The proof
   takes `m = Σ_j f j`, the number of minimal representatives whose source
   refinement has full refined parabolic subgroup.

This follows Bernstein and Zelevinsky, *Induced representations of reductive
p-adic groups I*, Ann. Sci. ÉNS (4) 10 (1977), §§2.12–2.13, printed
pp. 448–449 (`bernstein-zelevinsky-1977-induced-i`). There, the Geometrical
Lemma 2.12 glues `r_{N,G} ∘ i_{G,M}` from the functors `F_w`. In the proof of
Corollary 2.13, a quasicuspidal `ρ` has `r_{M',M}(ρ) = 0` for every proper
`M' < M`. Here a geometric piece survives only when its source refinement is
full, and Weyl invariance of induced classes identifies each induced
surviving piece with the original induced class.

## Constituent support

`localFieldMatrixQuasicuspidalCutConstituentSupport T hn B C` takes a smooth
finite-length quasicuspidal `σ` on the Levi subgroup of `B` and a subquotient
`π` of `I_B σ`. It proves `HasConstituentSupportIn (I_C (J_C π)) (I_B σ)`:
every irreducible subquotient of `I_C (J_C π)` is a subquotient of `I_B σ`.

1. The theorem above, through `map_ofRepresentation`, gives
   `[I_C (J_C (I_B σ))] = m • [I_B σ]`.
   `SmoothRep.hasConstituentSupportIn_of_class_natural_multiple` turns this into
   constituent support of `I_C (J_C (I_B σ))` in `I_B σ`. It compares
   composition multiplicities in the exact Grothendieck group.
2. `AllField.CuspidalSupport.normalizedJacquetSubquotient` shows that
   `J_C π` is a subquotient of `J_C (I_B σ)`.
3. The private `normalizedInduction_subquotient` shows that normalized
   parabolic induction along `C` preserves subquotients. A subquotient is
   presented by an injective map and a surjective map
   (`SmoothRep.isSubquotient_iff_exists`). Injectivity after induction is
   `LocalFieldData.normalizedParabolicInducedMap_injective`. Surjectivity is
   `Induction.smoothInductionSurjectivity` for the closed parabolic subgroup
   (`GeneralLinear.BlockShape.isClosed_parabolic`). Its hypotheses are met as follows:
   `LocalFieldData.generalLinearCompactOpen` gives a compact open subgroup
   inside every open subgroup of `GL_n(F)`. The two inducing representations,
   inflated to the parabolic and twisted by the half-modulus character, are
   smooth by `isSmooth_twist_iff` and `isSmooth_comp`.
4. `smoothSubquotientTransitivity` combines step 3, applied to step 2, with
   step 1.

## Dependencies

The proof depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. Its main inputs are the following.

| Input | Module | Use |
| --- | --- | --- |
| `localFieldMatrixParabolicPreservation` | `LocalFieldMatrixParabolicPreservationProof` | witness `h` |
| `localFieldRefinedParabolicPreservation` | `LocalFieldRefinedParabolicPreservationProof` | witnesses `hb`, `hc` |
| `localFieldMatrixGeometricGrothendieck` | `LocalFieldMatrixGeometricGrothendieckProof` | step 1 |
| `localFieldGeometricPieceClass_eq_refined`, `localFieldTransportedInductionClass_eq_source` | `LocalFieldMatrixInductionCommutationProof` | step 2 |
| `fullRefinedJacquetEquiv`, `fullRefinedInductionEquiv` | `Langlands.AllField.Representation.CuspidalSupport.AssociatedGeometricPiecesEquivalenceProof` | step 3, full refinement |
| `ofRepresentation_eq_zero_of_subsingleton` | `Langlands.Representation.Smooth.IrreducibleGrothendieckProof` | step 3, proper refinement |
| `hasConstituentSupportIn_of_class_natural_multiple` | `Langlands.Representation.Smooth.ConstituentSupport` | corollary, step 1 |
| `normalizedJacquetSubquotient` | `Langlands.AllField.Representation.CuspidalSupport.JacquetSubquotientProof` | corollary, step 2 |
| `smoothInductionSurjectivity` | `Langlands.Representation.Induction.SurjectivityProof` | corollary, step 3 |
| `generalLinearCompactOpen` | `Langlands.AllField.Group.GL.CompactOpenSupplement` | corollary, step 3 |
| `smoothSubquotientTransitivity` | `Langlands.Representation.Filtration.SubquotientAlgebraProof` | corollary, step 4 |

Modules without a prefix in the table are in
`Langlands.Representation.Aubert.General`. The theorem
`localFieldMatrixInducedWeyl` enters only through
`localFieldTransportedInductionClass_eq_source`. The page of
`LocalFieldMatrixInductionCommutationProof` records the dependencies of that
theorem and of the Weyl theorem on classification modules.
