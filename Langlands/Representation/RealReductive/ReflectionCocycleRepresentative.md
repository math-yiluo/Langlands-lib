# Changing a complex reflection representative

`conjugationCocycle` uses the value \(n^{-1}\sigma(n)\) for conjugation
\(\sigma\). Shelstad represents the cohomology class of a Weyl element using
\(\sigma(n)n^{-1}\). The inverse representative converts that value to its
inverse, by `conjugationCocycle_inv`. A reflection and its inverse act in the
same way on the Cartan, and a coroot evaluated at \(-1\) is its own inverse.

Suppose \(n^{-1}\sigma(n)=c\,t^{-1}\sigma(t)\), with \(t\) commuting with \(c\).
The cocycle of \(n t^{-1}\) is \(t\,n^{-1}\sigma(n)\sigma(t)^{-1}=c\).
The theorem `adjust_conjugationCocycle_in_subgroup` also proves that the new
representative lies in the same subgroup if both \(n\) and \(t\) belong to it.
Conjugating a Cartan element by \(n t^{-1}\) gives the same result as conjugating
it by \(n\) because \(t\) centralizes the Cartan. This supplies the equality of
cocycle values from a cohomology-class equality in the abelian Cartan
centralizer.

This computation applies to the cohomology class of a noncompact imaginary
root reflection in Shelstad, *Orbital integrals, endoscopic groups and
L-indistinguishability for real groups* (1983), §2.10, printed p. 2.23. Source
`shelstad-1983-orbital-integrals-realgroups` has SHA-256
`4ef2add05bf7e73cc0c46f44cf9117c486a9019a677cb89e7ce981dc15974700`.
