# Levi fibers of the parabolic subgroup orbit cell

Let \(j:M^\times\to A^\times\) be the inclusion of the Levi units,
and let \(J\) and \(H\) be the Levi and ambient stabilizers of the
ambient regular element \(X\). For a subgroup \(\Gamma\) containing
the ambient commutators, write \(R=H\Gamma\). The Levi subgroup
`parabolicLeviSubgroup` is \(j^{-1}(R)\), and
`parabolicCompactSubgroup` is the inverse image of \(R\) in the group
of compact coordinates \(K\). The Levi subgroup contains the Levi
commutators and is open if \(\Gamma\) is open. If \(\Gamma\) has finite
index, the Levi subgroup has finite index and there are finitely many
right cosets of the compact subgroup.

At a fixed \(k\), the fiber consists of the \(Jm\) with \(j(m)k\in R\).
If \(j(m_0)k\in R\), then \(j(m m_0)k\in R\) is equivalent to
\(m\in j^{-1}(R)\) by cancellation in the subgroup. Since \(j(J)\)
lies in \(H\), the fiber is the right translate by \(m_0\) of the
orbit cell for \(j^{-1}(R)\) on \(J\backslash M^\times\). The fiber is
constant on each right coset of \(K\cap R\) because \(R\) is normal.

`SubgroupParabolicOrbitCellsStatement` expresses the resulting
finite decomposition. Choose a representative of every compact
right coset and retain the cosets with a nonempty Levi fiber.
For each retained coset choose one Levi unit in its fiber. The
products of the resulting translated Levi cells with their
compact right cosets are disjoint and cover the parabolic cell.

These are group-theoretic consequences of the two-block parabolic
coordinates for orbital integrals. The parabolic reduction of
orbital integrals is given in Harish-Chandra, *Admissible invariant
distributions on reductive \(p\)-adic groups* (1999), §1.4, pp. 10–11.
