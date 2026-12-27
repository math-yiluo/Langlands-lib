# Reading the Jordan decomposition from a geometric exponential pair

For the descent at a prime-to-residue-characteristic point in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§4.3–4.4 and 5.4, one
needs the logarithm of the exponential factor in the connected centralizer.
This module derives it from `DiagramExpPair` in the original Levi for a
vector given in the coordinates of a group mapping into the centralizer Levi.

`CentralizerLevi.exponentialVector` maps the vector into the Lie algebra
of the connected centralizer. Differentiating the Levi inclusion square
computes its image in the original group. The bound on the original
group descends to its closed Levi, so `diagramGeometricExp` converts the
geometric pair to a topologically nilpotent vector and its rational
exponential. Both conditions are preserved by the ambient inclusion.

The adjoint automorphism of the prime-to-residue-characteristic point fixes
the connected centralizer inclusion. Its differential therefore fixes the
ambient vector. By naturality and uniqueness of the exponential it fixes
the group factor too. Together with topological unipotence, the finite
order condition and the specified product, this gives `jordan_of_pair`.

`log_of_pair` applies the Jordan logarithm theorem to this product. The
resulting subgroup logarithm and `exponentialVector` have the same image
by uniqueness of the ambient logarithm. The differential of the closed
centralizer inclusion is injective, giving equality in the subgroup.
