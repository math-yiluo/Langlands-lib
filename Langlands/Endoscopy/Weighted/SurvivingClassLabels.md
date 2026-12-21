# Labelling the surviving pairs by rational classes

`Unramified.SurvivingClassLabelsStatement` is the passage from the
parametrization on geometric points to the rational representatives in
Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, between the definition of \(\Xi\) and formula (2).
It separates the finite counting argument from the construction of the
matching locus and the support and centralizer computations.

## Inputs

Fix a regular row \(r\) of `InducedRegular` over a characteristic-zero
nonarchimedean local field. The rational Levi group \(R\) is embedded by
\(j\) in the geometric group and by \(f\) in the ambient rational group,
with image `P.M` under \(f\). A `DescentFamily` on the geometric side
has members \(\phi(p)\) for \(p\in\Xi\), twist \(y=\mathrm{index}(p)\)
and subgroups \(j(I_y),j(N_y)\). Its rational realizations \(\psi(p)\)
lie in the matching locus and meet every Levi class in it. For each
\(g\in R\) and \(p,q\in\Xi\) the conjugation equation from \(p\) to \(q\)
must agree under the two embeddings.

The statement uses three further inputs.

* If an ambient conjugate of \(\psi(p)\) lies in the hyperspecial coset,
  its twist survives, as in the application of §5.4 (1).
* For a surviving pair, transport of the connected centralizer of its
  representative by right conjugation by \(g\in P.M\) gives
  \(Z(\psi(p))\cap f(N_y)\). Here \(g\) carries the representative to
  \(\psi(p)\), so subgroup transport uses \(\operatorname{Int}(g^{-1})\).
* The surviving twists form a finite nonempty set of size \(n\), and
  \([I_y:N_y]=n\) for every such twist.

## Result

An enumeration of the survivors by `Fin n` exists. For **any** such
enumeration \(z\), take \(\iota(i)=\{p\mid\mathrm{index}(p)=z(i)\}\).
There are `SurvivingClasses` on these fibres with subgroups
\(f(I_{z(i)}), f(N_{z(i)})\) and members \(\psi(p)\).
The labels give rational representatives and the data include conjugators
to the members. Every missed label has its entire ambient conjugacy class
disjoint from the hyperspecial coset.

Each \(\iota(i)\) is finite and may be empty. For each attained label
\(k\), write \(m\) for the index of its supplied connected subgroup in the
full ambient rational centralizer. The size of the fibre of the label
map times \(m\) is \(n\), so the size is \(n/m\).
Indeed the conjugacy fibre count applies to the restricted family.
The full centralizer lies in the Levi by commutativity and containment
of the defining split subgroup. The positive product forces each attained
fibre to be finite, and the original representative set is finite.
