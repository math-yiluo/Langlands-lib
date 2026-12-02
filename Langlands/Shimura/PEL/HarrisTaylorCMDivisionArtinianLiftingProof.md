# Division-case Artinian lifting of normalized Harris CM classes

`divisionCMArtinianLifting` proves the proposition
`DivisionCMArtinianLiftingStatement` of the module
`HarrisTaylorCMDivisionPremiseStatements`, for all of its parameters: the
number fields \(E\), \(F\), \(L\), the algebra \(A\), the central simple
unitary data \(D\), the normalized Harris signature charts \(C\) and every
named prerequisite hypothesis of that proposition. Its type is exactly that
proposition.

## The statement

Suppose \(D\) is a division algebra and let \(U\) be a small level. Let
\(\varphi\colon B'\to B\) be a surjection of local Artinian rings in `Type`
with \(\mathfrak m_{B'}\cdot\ker\varphi = 0\), and let
\(\beta\colon\operatorname{Spec}B'\to\operatorname{Spec}F\) be any structure
morphism. Then every class of the normalized class presheaf
`smallLevelClassPresheafTower` at \(U\) over the test
`specTest B (Spec φ ≫ β)` is the restriction along `specTestMap φ β` of a
class over `specTest B' β`. This is `CMLevelArtinianLiftingStatement` of the
module `HarrisTaylorCMDivisionCriteria` at every small level. On these
connected bases the classes are the normalized joint classes of polarized
abelian schemes with \(A\)-action, normalized CM Lie condition and adelic
level orbit, up to rational isogeny. The proof lifts the classes themselves.

## The proof

The proof composes two theorems of the Library.

1. **Geometric lifting.** `divisionCMPolarizedActionArtinianLifting` (module
   `HarrisTaylorCMArtinianPolarizedLiftingProof`) proves
   `DivisionCMPolarizedActionArtinianLiftingStatement`. Take a division
   algebra and an elementary surjection of local Artinian rings as above.
   Then a normalized positive polarized rational action over the smaller ring
   lifts to the larger ring. The actual reduction of the lift is equivariantly
   rationally isometric to the given representative.
2. **Reduction to geometric lifting.**
   `divisionCMArtinianLifting_of_polarizedActionArtinianLifting` (module
   `HarrisTaylorCMArtinianReduction`) proves
   `DivisionCMArtinianLiftingReductionStatement`. This is the implication from
   `DivisionCMPolarizedActionArtinianLiftingStatement` to
   `DivisionCMArtinianLiftingStatement`. Its proof works with the restriction
   map of the presheaf along the test morphism. It lifts an actual class
   representative together with its level orbit. The steps are:
   - reflect the normalized determinant and dimension conditions along the
     rational isometry;
   - use surjectivity of the induced map of pointed monodromy groups;
   - pass from the pointed to the unpointed class towers by evaluation;
   - pass to the componentwise presheaf through the unique connected
     component of each local Artinian spectrum.

`divisionCMArtinianLifting` applies the theorem of step 2 to the theorem of
step 1, with the same parameters. The division hypothesis, the small level
and the Artinian data pass through unchanged. The theorem of step 1 is stated
without the CM hypothesis on \(F\); here that hypothesis is in force, as
the target statement assumes it.

## Relation to the literature

The informal counterpart is the smoothness assertion in Kottwitz, *Points on
some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992),
§5, printed pp. 391–392. For sufficiently small \(K^p\), Kottwitz states that
the moduli scheme \(S_{K^p}\) is smooth over
\(\mathcal O_E\otimes\mathbb Z_{(p)}\), proved by Grothendieck–Messing
deformation theory. The Lean statement concerns only test bases over
\(\operatorname{Spec}F\), which are of characteristic zero. Its proof follows
the Library route described above, not Grothendieck–Messing theory. The
theorem asserts nothing about representability, properness or extension over
discrete valuation rings.
