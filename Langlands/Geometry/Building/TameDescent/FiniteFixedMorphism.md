# Smooth morphisms of finite fixed subgroups

`SmoothFiniteFixedMorphismStatement` applies over a field where the order
of the finite acting group is invertible. A smooth equivariant homomorphism
between smooth affine groups induces a smooth homomorphism between their
closed fixed representatives.

The proof factors the homomorphism through the fixed target on test
schemes. A tangent vector of the ambient source belongs to the image of
the fixed subgroup's Lie algebra precisely when it is fixed. This is
checked on the points over the dual numbers that reduce to the identity.
The ambient differential lifts any fixed tangent vector of the target.
Averaging a lift over the finite group preserves its image and makes it
fixed. The differential on fixed Lie algebras is therefore surjective,
and both fixed groups are smooth by the square-zero fixed-point theorem.

The result is the case of a finite group of invertible order in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
2.11.5(1)–(2), printed p. 132. Part (1) identifies the tangent space of
the fixed locus with the fixed tangent vectors. Part (2) states that a
smooth morphism induces a smooth morphism of fixed loci. The Lean proof
does not use that proposition. It averages tangent lifts on Lie algebras
as described above. The averaging is the analogue, for tangent vectors,
of the coprime cohomology argument of Prasad–Yu, *On finite group actions
on reductive groups and buildings*, Proposition 1.1, printed pp. 547–549.
