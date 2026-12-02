# Proof of the prime branch of Proposition 4.8 with restricted regular cyclic induction

Module `Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicPrimeBranchProof`.

## Result

`proposition48RestrictedCyclicPrimeBranch` proves
`Proposition48RestrictedCyclicPrimeBranchStatement.{uF, uV}` for arbitrary
universes `uF`, `uV`.

In the exact-stabilizer prime branch for Harris (1998), Proposition 4.8, the
proof uses `RestrictedCyclicRegularInductionStatement`, the restricted form of
Arthur–Clozel Lemma III.6.4 and, in prime degree, Theorem III.4.2(e). The
hypothesis on the Mackey components is
`Q.HasDistinctSupercuspidalMackeyComponents D`, the distinctness for constituents
that are supercuspidal above the auxiliary place and above its complex conjugate. Its
conclusion is `Q.HasParameterSolution` for the original inducing character `Q.ξ`.

The module has two theorems.

- `proposition48RestrictedCyclicPrimeBranch_of_inputs` is the argument. Its premises
  are interfaces 1–6 and 8–12 of
  `Proposition48ExactStabilizerPrimeBranchReductionStatement`, the conclusion `hcsd`
  of the conjugate self-duality interface 7 after its rigidity premise is discharged,
  the restricted regular cyclic induction (`hB2`), the totally complex form
  `CyclicWeakInductionSupercuspidalTCStatement` of B4, restricted B7
  (`RestrictedCyclicWeakBaseChangeComplexPlaceStatement`) and the bridge
  `CuspidalComplexParameterBridgeTCStatement`; then `Q`, `D` and the hypotheses of the
  branch except `Q.IsSpaced`.
- `proposition48RestrictedCyclicPrimeBranch` applies it to the Library's proofs of
  the interfaces.

## The argument

The argument follows the thirteen steps of `proposition48ExactStabilizerPrimeBranch_of_inputs`
(`HarrisProposition48ExactStabilizerPrimeBranchReductionProof`) for the prime-orbit case
of Harris's proof (printed p. 203). Steps 4 and 5 use the supercuspidality of the Mackey
components to supply the restricted induction in step 7. The problem `Q` is
exact-stabilizer valid, `D/Q.E` is Galois and cyclic of prime degree, and
`Nat.card (Q.MackeyIndex D) = [D : Q.E]`. Each double coset has an untwisted solution
of its child problem. The fibres of
`D` above `Q.Ps.v` and above `conjPlace Q.E Q.Ps.v` are subsingletons
(`finitePlacesAbove_subsingleton`, from the unique places of `Q.L` in the validity
hypothesis).

1. Interface 1 (`Proposition48MackeyFibreStatement`) gives `D ≤ Q.conjugateField 1`
   and identifies the Mackey double cosets as the fibres of restriction to
   `D`. Thus `a` and `a'` have the same double coset exactly when they agree on `D`.
2. The child `R` of the trivial double coset comes with a cuspidal realization `S`
   over `R.E` that is a weak automorphic induction of `R.ξ`, is conjugate self-dual
   and supercuspidal at `R.Ps.v`, and has induced complex-place parameters.
   The child data supply a ring isomorphism `e : R.E ≃+* D` and identify `R.ξ`
   with the transport of the Mackey character of the trivial double coset.
3. `T₀ := S.arithmeticComap e.symm` is a cuspidal realization over `D`. Interface 3
   makes it a Mackey constituent of the trivial double coset. Interfaces 10 and 8 give
   it a unitary central character. Interface 9 makes its class supercuspidal at
   `w₀`, the place of `D` above `Q.Ps.v` that is the image of `R.Ps.v`. Interfaces 11
   and 9 make it supercuspidal at `wc`, the image of the complex conjugate of
   `R.Ps.v`, which lies above `conjPlace Q.E Q.Ps.v`
   (`HarrisDatum.conjPlace_liesOver`).
4. **`T₀` is stable under no nontrivial element of `Gal(D/Q.E)`.** Let `σ' ≠ 1` and
   let `τ` be a prolongation of `σ'` to `Q.L`. By step 1 the double cosets of `1` and
   of `τ` are different. Interface 2
   (`Proposition48MackeyConstituentGaloisConjugateStatement`) says that the conjugate
   of the class of `T₀` by `σ'` is a Mackey constituent of the double coset of `τ`.
   If the class of `T₀` were stable under `σ'`, `T₀` itself would be a Mackey
   constituent of both double cosets, and
   `HasDistinctSupercuspidalMackeyComponents`, applied to `T = U = T₀` with one
   presentation `P` of `T₀` supercuspidal at `w₀`, would say that the component of
   `P` at `w₀` differs from itself. The four supercuspidality hypotheses of the
   predicate are those of step 3.
5. **The conjugates of `T₀` are supercuspidal at `w₀` with other components.** For
   `σ' ≠ 1` let `U := T₀.arithmeticComap σ'⁻¹`. It represents the conjugate of the
   class of `T₀` by `σ'` (`IsoClass.isGaloisConjugate_galoisConj`), it has a unitary
   central character by interface 8, and it is supercuspidal at `w₀` and at `wc`
   by interface 9. The automorphism `σ'` fixes both places because the fibres are
   subsingletons. By
   interface 2 it is a Mackey constituent of the double coset of `τ`. So
   `HasDistinctSupercuspidalMackeyComponents`, applied to `U` and `T₀`, gives a
   presentation `PU` of `U`, supercuspidal at `w₀`, whose component there is not
   isomorphic to that of `P`. The presentations from this step supply local
   hypotheses of restricted B2 and of B4.
6. `Q.Ps.v ≠ conjPlace Q.E Q.Ps.v` by interface 12. The Mackey character of the
   trivial double coset is unitary because it is `Q.ξ` composed with a norm
   (`Proposition48Problem.mackeyCharacter_one_eq_normComp`, `normComp_isUnitary`), and
   `Q.ξ` is unitary because it is conjugate inverse
   (`HeckeConjugateInverse.isUnitary_of_isConjugateInverse`).
7. **The class over `Q.E`.** `RestrictedCyclicRegularInductionStatement` is applied
   with `F := Q.E`, `E := D`, the pair of places `w₀`, `wc`, the realization `T₀`
   with the presentation `P`, and the Hecke character `Q.mackeyCharacter D 1` of the
   field `Q.mackeyField D 1 ⊇ D`. The prime step and place data give prime degree,
   distinct conjugate places and both uniqueness statements. Steps 3 through 6
   supply the unitary central character of `T₀`, supercuspidality of `P` at `w₀`
   and of `T₀` at `wc`, global non-stability, distinct supercuspidal conjugates,
   unitarity of the Mackey character and the weak induction relation. This gives a
   cuspidal class `Π` over `Q.E` that is a weak automorphic induction of `T₀`.
8. Interface 5 makes `Π` a weak automorphic induction of `Q.ξ`.
9. `hcsd` makes `Π` conjugate self-dual.
10. B4, in its totally complex form, makes `Π` supercuspidal at `Q.Ps.v`. It takes a
    generator of `Gal(D/Q.E)` and the conjugates of step 5 for its nontrivial powers.
11. Interfaces 10 and 11 give `Π` a unitary central character and a supercuspidal
    component at `conjPlace Q.E Q.Ps.v`.
12. Restricted B7, second part, with interfaces 3 and 4, gives the induced
    complex-place parameters of `Π` from those of `S`.
13. Interface 6 with the bridge gives the regular algebraicity of `Π`.

The conclusions of steps 8, 9, 10, 12 and 13 are `Q.HasParameterSolution`.

## The exact target

`proposition48RestrictedCyclicPrimeBranch` introduces the seven premises of the
statement, the problem `Q`, the field `D` and the hypotheses of the branch. It applies
the argument with `proposition48MackeyFibre`,
`proposition48MackeyConstituentGaloisConjugate`, `proposition48MackeyChildTransport`,
`proposition48PrimeInducedParameterStages`, `proposition48PrimeInductionStages`,
`proposition48InducedParameterRegularAlgebraic`,
`arithmeticComapUnitaryCentralCharacter`, `arithmeticComapSupercuspidalComponent`,
`conjugateSelfDualUnitaryCentralCharacter`,
`conjugateSelfDualSupercuspidalConjPlace` and `splitPlaceNeConjPlace`. It uses
`weakInductionConjugateInverseSelfDual` applied to the premise
`CuspidalSpectralRigidityStatement` for conjugate self-duality. The application
passes restricted B2, restricted B7 and the bridge, and specializes B4 to
totally complex base fields.

The statement retains Theorem 1.2 with multiplicity
(`Harris1998Theorem12CuspidalMultiplicityStatement`),
`Proposition48IsobaricInvarianceStatement` and `Q.IsSpaced` from
`Proposition48ExactStabilizerMultiplicityPrimeBranchStatement`. The proof uses the
other hypotheses.

## Sources

- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field,
  `n < p`*, Invent. Math. 134 (1998), proof of Proposition 4.8 in the case where the
  Mackey classes form a principal homogeneous space under `Gal(E_{t-1}/E)`, printed
  p. 203. The classes `Π(e, t-1)` over the intermediate field are permuted simply
  transitively by the Galois group and have distinct components at the auxiliary
  place, the automorphic induction `Π = AI_{E_{t-1}/E} Π(e, t-1)` exists by
  Arthur–Clozel, Lemma III.6.4, and it is supercuspidal at the auxiliary place by
  Henniart–Herb, Proposition 5.5. Steps 4 and 5 establish that the base point
  `T₀` is moved by every nonidentity element and that its conjugates have
  different components at the auxiliary place.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
  the Trace Formula* (1989), Chapter III, Theorem 4.2(e) (printed p. 202) and Lemma
  6.4 (p. 217) give the automorphic induction of a cuspidal representation moved by
  every nonidentity element of the cyclic Galois group. The argument applies it in the restricted form
  `RestrictedCyclicRegularInductionStatement`, whose hypotheses steps 3 to 6
  establish.
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001), §5.9, printed pp. 180–181, for passage from `j + 1` to `j`
  by automorphic induction in the cyclic extension `F_{j+1}/F_j`.
