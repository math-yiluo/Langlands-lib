# The finite-level comparison from the period lattice to Tate torsion

For a complex exponential of an actual abelian scheme over `Spec ℂ`, write
`Λ` for the kernel of the exponential in the chosen Lie coordinates.
`periodTorsionMap` sends `v ∈ Λ` to the section `exp(v/n)` at each positive
integer `n`. This is a point of the actual kernel of multiplication defined
by `GroupScheme.Tate.Level` on the identity test. Multiplication by `n` of
the point is `exp(v) = 0`. Surjectivity follows by lifting an `n`-torsion
point through the quotient exponential and multiplying its lift by `n`.
The map kills a period precisely when division of that period by `n` stays
in `Λ`. This gives the quotient description `Λ/nΛ` of the finite level.
For `n ∣ m`, the transition multiplies `exp(v/m)` by `m/n`, yielding `exp(v/n)`.

For an exponential system, `periodMap` restricts the actual complex Lie
differential to the kernels. The Lie differential commutes with scaling by
`1/n`, and naturality of the exponential identifies the resulting image
with the actual finite Tate map.

The comparison is the period-lattice realization of the integral homology
to Tate map in Milne, *Abelian Varieties* (1986, author revision 2022), §15
and §16, Example 16.3, printed pp. 30–31. The identification of the period
lattice with integral homology for a complex torus is described in Milne,
*Introduction to Shimura Varieties*, §6, equation (31), printed p. 317
(PDF p. 329).

- Literature ID `milne-abelian-varieties-1986-author-2022`, SHA-256
  `bffdf81c57c77420b5454b31270007989d12f332abea62424be15c424079fc7c`.
- Literature ID `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
  `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
