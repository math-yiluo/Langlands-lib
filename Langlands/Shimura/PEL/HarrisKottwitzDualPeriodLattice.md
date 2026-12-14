# Integral descent of the dual period lattice

Let $J\subseteq L$ be the field fixed by $\sigma^r$, and let $O\subseteq J$ and $W\subseteq L$ be integral domains with these fraction fields. Assume $O=J\cap W$ inside $L$. Given a period basis as in `HarrisKottwitzDualPeriod`, `fixedLattice` is the $O$-span of the descended dual basis.

Suppose the original basis comes from a $W$-basis of $V$. By `fixedBasis_repr`, coordinates in the descended dual basis map to evaluations on the original basis. The intersection assumption therefore turns membership in the descended lattice into integrality of each evaluation. The criterion `dual_baseChange_iff` from `HarrisKottwitzCrystalIntegralDual` and expansion in the basis show that this is precisely extension from a functional on $V$. This proves `mem_fixedLattice_iff_extend`.

The theorem `fixedLattice_selfDual` assumes the ambient self-duality criterion in the form given by `VirtualDatum.frameOperator_selfDual`. If the scaling factor of `FixedForm` is a unit of $W$, a pairing value in $J$ lies in $O$ exactly when the ambient pairing takes a value in $W$. Thus a lattice vector pairs integrally with every other lattice vector. Conversely the descended basis tests integrality on the original dual basis. Induction on its $W$-span gives the ambient criterion on every integral functional and hence membership in the descended lattice.
