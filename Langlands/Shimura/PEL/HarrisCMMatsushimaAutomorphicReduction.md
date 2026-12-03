# Transfer of the automorphic occurrence to the Harris CM tower

`cmHarrisComplexBettiOccurrence_of_automorphicComparison` takes a
nonzero vector of the specified finite representation fixed by the
ordinary level \(K_U=(\operatorname{inverseOpposite} U.\mathrm{obj}).\mathrm{subgroup}\).
The cohomological embedding tensors that finite representation with
the irreducible archimedean module. The central map \(z\) lands in the
archimedean stabilizer, commutes with it, and has trivial adjoint
action. The theorem assumes invariant complements on fixed-level
forms and an injective Hecke comparison to the complex Betti tower
for every character of the source of \(z\). The embedding and its
matching inverse coefficient character give a nonzero Hecke map to
relative cohomology in degree \(i\). Composing with the given
comparison preserves nonvanishing.

`cmHarrisMiddleDegreeOccurs_of_automorphicComparison` also assumes the
division hypothesis, admissibility of \(\pi_f\), a specified complex
uniformization, and the transporter-natural Betti and \(\lambda\)-adic
comparison. The Hecke-linear injections for all characters may use
the Betti fixed-vector identification, which follows from the given
\(\lambda\)-adic fixed-vector comparison. The scalar transfer gives
`CMHarrisMiddleDegreeOccurs` for the supplied representation and
coefficients.

The compact relative-cohomology decomposition with finite-dimensional
coefficients is in Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, VII.5.2.
Kottwitz, *On the \(\lambda\)-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), §1, p. 655,
gives the Matsushima multiplicity formula for an absolutely
irreducible finite part and coefficient representation. The Lean
reduction uses `SimilitudeAutomorphicCharacterOccurrence` for the
algebraic occurrence and `HarrisCMMatsushimaBettiReduction` for the
scalar changes.
