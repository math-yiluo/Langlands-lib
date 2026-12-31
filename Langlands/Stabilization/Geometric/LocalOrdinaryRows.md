# Ordinary germ rows for the cuspidal difference

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 29–32, reduces (3.1) to cancellation in the germ expansion (3.3).
The ambient term is treated by descent away from the centre and by
elliptic comparison and parabolic vanishing at the centre. The remaining
ordinary Shalika expansion is (3.4). The compact variant gives (3.8) on
p. 38. This module assembles these steps for the ordinary local map from
the indicated comparison, descent and support inputs.

## A choice at each Levi centre

`OrdinaryGermRows T a P Q D` consists of an ambient germ centre, a finite
family of intermediate terms, an endoscopic and an invariant top germ,
the paired expansions, and `SourceTopTerms` for every orbital test
annihilating the translated parabolic vectors of \(T\). The intermediate
terms use the integral and germ domains \(P,Q\). There are two constructions.

* `of_top` uses `TranslatedUnipotent.OrdinaryTop`. For two parallel
  descents it retains the two sums. At a central translate
  `ordinaryCentral` uses the test condition precisely on the parabolic
  coordinates and the supplied coordinate comparison on their complement.
* `of_noncentral` takes `NoncentralGermComparisonStatement` as an
  independent input. It applies the statement with the raw orbital
  expansion, lower recursion, identification of the invariant proper terms,
  stable fibre maps, target charts, proper germ fibres and elliptic
  centralizer families. The resulting `PairedGermExpansion` uses the same
  representative \(g\) on both sides. In particular the common ambient
  contribution can be nonzero in each expansion.

The lemma `common` uses the coordinate constructor `SourceTopTerms.central`
for this last algebraic step. That constructor needs only a basis of the
supported subspace, coordinate comparison on a specified set and test
vanishing on its complement. It imposes no centrality condition. The
subspace is finite dimensional by `geometricAt_regularNear`, duality
and the local test finiteness at the ambient centre. Take any finite
basis, compare all coordinates by reflexivity and leave the complement
empty. This argument makes no identification of a noncentral fibre
with a translate of a unipotent fibre.

`shalika` applies `weightedDefect_source_germ`. Earlier integral comparison
and paired developments give the lower germ comparisons. The other
induction hypothesis compares the intermediate integrals at strictly
larger Levis. The regular equisingularity statement supplies convergence
to the filter of the paired expansions. The resulting eventual identity
on common regular indices \(i\) is
\[
 (I_M^E-I_M)(\mathrm{ev}_i,f)
   =(I_M^E-I_M)(D.\mathrm{ordinary}(\mathrm{ev}_i),f).
\]

## Height slices and fixed character

`SourceCentre.ordinary_germs_of_rows` takes rows at every occupied centre.
`zero_slice` puts each projected test in the required parabolic null
space. `Evaluations.ordinary_germs` then supplies orbital representatives
with the prescribed singular values and agreement on nearby regular rows.

`ordinary_formula_of_rows` uses these representatives in
`existsUnique_projected`, with the selected height section. Its other
inputs include the central inclusion with surjective lift, ordinary
descent data, translation for the invariant recursion, the compact
modification with its original rows identified and `CompactRow` data
for both modified rows. Subtraction gives the compact support and
translation data for the modified difference. The induction hypotheses
and `OrdinaryDescent.vanish` give cuspidality along the supplied family,
which must cover all proper Levis for full cuspidality.

The invariant integral descends to character distributions by translation.
The endoscopic integral descends by adding back the invariant term to
the realized difference. The theorem obtains the unique pair of
`OrdinaryIntegrals` and the unique cuspidal map satisfying the stated
identities. `Realizes` includes the regular and singular evaluations and
a compact lift \(\kappa\). Applying `Evaluates.corrected_iff` to the
correction gives, on every character distribution \(d\),
\[
 I_M^E(d,f)-I_M(d,f)
   = d(\kappa f) -
      \bigl(\widetilde d(\theta_M^E f)-\widetilde d(\theta_M f)\bigr),
\]
where \(\widetilde d\) acts on the almost compact orbital classes.
Uniqueness is asserted for the pair and the cuspidal map. The compact
lift is existential.
