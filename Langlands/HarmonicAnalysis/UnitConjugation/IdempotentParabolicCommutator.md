# Upper-corner units are commutators

Let \(e\) be an idempotent in an algebra \(A\) over a field in which two is nonzero.
The upper-corner units have the form \(1+z\) for \(z\in eA(1-e)\). The element
\(d=1+e\) is a unit with inverse \(1-\tfrac12e\). Because \(ez=z\), \(ze=0\),
and \(z^2=0\), one has \(d(1+z)=(1+z)^2d\). It follows that
\([d,1+z]=1+z\), with commutator convention \([g,h]=ghg^{-1}h^{-1}\).

`upperCornerUnits_le_commutator` proves this inclusion for the upper-corner
subgroup of `IdempotentParabolicGroup`. For a finite-dimensional semisimple
algebra over a characteristic-zero nonarchimedean local field, the
cocharacter \(t\mapsto (1-e)+te\) has weights \(0,+1,-1\) on the idempotent
centralizer, upper corner and opposite corner. These spaces give the Levi
algebra and the two nilradicals of the corresponding parabolic pair. Harish-Chandra
uses the general parabolic decomposition in *Admissible invariant
distributions on reductive \(p\)-adic groups* (1999), §1.2, pp. 6–8, and
applies it to nonelliptic Cartans in §1.4, pp. 10–11. The commutator
calculation places the upper-corner units inside every subgroup containing
the ambient commutators in this two-block setting.
