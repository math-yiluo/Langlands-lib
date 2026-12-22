# Dimension and generic stalk of a simple support

`SupportGeometryStatement` isolates the geometry used in the proof of Theorem 7.3.1 of Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 115, and the passage to Proposition 7.2.2 on pp. 115–116.

Let $X$ be an irreducible scheme of finite type and dimension $s$ over a finite field or an algebraic closure of a finite field, with $\ell$ invertible. For the closed support $Z$ of a simple perverse sheaf, there is a natural number $z=\dim Z$ with
$$
\operatorname{codim}_X Z+z=s.
$$
Here `schemeCodim` is the infimum of point codimensions on $Z$. For every simple perverse sheaf $R$ with this same closed support, $\mathcal H^{-z}R$ has the local form `GenericSupportForm` and has nonzero geometric fibre at the generic point of $Z$. The local form gives a nonzero lisse sheaf pushed forward along the restricted closed immersion on an ambient open meeting $Z$.

The dimension formula uses the generic point of the irreducible support, where the infimum is attained. The generic fibre assertion records the nonvanishing needed when the stalks of simple constituents are used in the support filtration. Freeness of the action on a support summand is a separate hypothesis in `SupportGeometryAt`.
