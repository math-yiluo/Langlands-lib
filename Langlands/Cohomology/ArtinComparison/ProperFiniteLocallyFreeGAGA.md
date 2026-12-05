# Proper GAGA for finite locally free complex algebras

`ProperFiniteLocallyFreeGAGAStatement` states a consequence of proper GAGA
for a smooth proper complex scheme `R`. Given a sheaf of commutative
algebras `A` over the scalar holomorphic sheaf on `R(ℂ)`, finite locally
free as a module, there is a finite flat relative scheme `B ⟶ R`. For each
open immersion `X ⟶ R` and each pullback `Y ⟶ X` of `B`, it asks for the
following data in `FiniteGAGAComparison`.

- Sections of the algebraic algebra on each algebraic open `U` of `X`
  map to sections of `A` on the complex locus of the image of `U`. These
  maps commute with restriction to smaller algebraic opens.
- On affine `U`, for a complex point `x` of `U`, the fibre algebra
  `ℂ ⊗[Γ(X, U)] Γ(Y, q⁻¹U)` is isomorphic as a complex algebra to the
  stalk of `A` at the image of `x`, modulo the scalar germs vanishing there.
  The tensor factor `ℂ` uses evaluation at `x`. The isomorphism sends
  `1 ⊗ b` to the class of the germ of the image of the section `b`.

The formulation is derived from SGA 1, Exposé XII, Théorème 4.4 and
Corollaire 4.6, printed pages 249–251. The coherent module equivalence
algebraizes the multiplication and the unit of the analytic algebra. The
corresponding coherent algebra gives the finite morphism. The stalk
comparison of Théorème et définition 1.1 and Proposition 1.3.1 is
faithfully flat at closed points. It descends flatness of the coherent
algebra there, and the flat locus is open in the Jacobson base. The
comparison on opens uses restriction of analytification from 1.1(a)
and scalar extension of modules from 1.3. Tensoring that comparison at
the common residue field `ℂ` gives the displayed fibre formula.

The registered source is `sga1-arxiv-math-0206203v2`, SHA256
`8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`.
