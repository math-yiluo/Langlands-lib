# Compatibility of Henniart's candidate with cyclic base change

`candidateBaseChangeCompatibility` proves `CandidateBaseChangeCompatibilityStatement`
at independent universes `uK`, `uW` and `uV`. For every prime `p` and cyclic step
`S` of degree `p`, it gives a weak cyclic base change map `Ch` that is compatible with
Henniart's candidate (CI1), and it shows that the candidate over `S.top` is Galois
equivariant (CI2). The route follows Henniart (2000), §§3–4.

## The proof

1. Candidate existence at `.{uK, uW, uV, uW, uK}` is `candidateExistence`. Here the
   local-constant universe is the Weil-carrier universe `uW` and the quotient universe
   is the field universe `uK`. These are the levels at which the two reductions below
   consume it.
2. Fix `p` and `S`. `candidateCompatibleWeakBaseChangeReduction`, applied to candidate
   existence and `S`, gives one map `Ch`. This map satisfies the weak cyclic base change
   laws and (CI1) in every rank with the required stable images.
3. `candidateGaloisEquivarianceReduction`, applied to the same candidate existence proof
   and `S`, gives (CI2) for the rank extension over `S.top`. This equivariance depends
   only on `S`, so it joins the two properties of `Ch` in the conclusion.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
