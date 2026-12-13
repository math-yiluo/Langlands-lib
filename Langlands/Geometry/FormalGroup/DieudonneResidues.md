# Integral functionals and torsion pairings

The module supplies the linear algebra for the passage from Cartier to Serre duality in the contravariant convention of Fontaine, *Groupes p-divisibles sur les corps locaux*, III §§5–6, pp. 155–162. Write $W$ for the Witt ring and $L$ for its fraction field. The residue map $a\mapsto [a/p^n]$ identifies $W/p^nW$ with the $p^n$-torsion in $L/W$. These maps agree as $n$ varies when the source transition is multiplication by the appropriate power of $p$. Their kernels have zero intersection by adic separation.

For a system with free limit $M$, an integral form on $M$ induces a torsion-valued form on each level by taking residues. Conversely every such form at level $n$ lifts to an integral form by projectivity of $M$, since its values lie in the image of the residue map. Applying the same lifting argument to multiplication by $p^n$ describes the kernel of reduction on forms.

Suppose a second system is identified with the torsion duals and its restriction maps are adjoint to the first system's injections. Then the forms induced by any integral functional define a compatible section of the second system. The first-level comparison and `DieudonneSystem.bijective_of_mod` show that this correspondence is bijective. Its inverse `pairedEquiv` recovers the finite pairings on representatives at every level.
