# The orbit integral for a whole support grade

This is a derived realization of the geometric lemma step in AGIKMS §4.3, pp. 84–86, for a row assignment that preserves each source block. It makes the section representing a Jacquet class explicit.

`OrbitData` consists of refinements realizing the two intersection subgroups and measures for the orbit integral. For positive ambient rank, `orbitData` chooses these once for the assignment and topological data. The choices are independent of the representation and the section.

Suppose the cell occurs at index `i` in the support order. Its representative is the permutation matrix `w` given by the assignment. `supportEquiv` identifies the graded Jacquet representation with normalized refined induction on the row Levi. It composes the support-to-orbit isomorphism, compact orbit integration twisted by the inverse half-modulus, and transport to the refinement.

`supportEquiv_eval` takes a section `f` in the upper support step and obtains a single compactly induced section `g` on the orbit by restriction, with `g(q) = f(w⁻¹ q)`. At every Levi element the image of the support class, evaluated and lifted through the full refined Jacquet equivalence, equals `orbitValue` of `g`. This is the algebraic quotient integral followed by inverse half-modulus scaling and coefficient transport back to the source space. The proof uses the support restriction identity on coinvariants and the evaluation formulas for the transport and compact integral. It keeps the quotient measure chosen in `OrbitData`.
