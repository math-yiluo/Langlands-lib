# Semistandard flags and the induction subgroup

This module expresses the block conditions of `ArchimedeanFlagInduction` and `ArchimedeanEvenFlags` in terms of the geometric flags in AGIKMS §§1.1–1.3. For an integer labeling $l$ of the coordinate axes, write
\[
  V_t(l) = \{v : v_i=0\text{ whenever }l(i)>t\}.
\]
`step lab K t` is this subspace. `FixesFlag lab g` requires $gV_t(l)=V_t(l)$ for every integer $t$. The coordinate order may be arbitrary.

* For `FlagPair` with `HasScalarSplit`, `mem_induction_iff_fixes` identifies MAN with the flag stabilizer and `mem_levi_iff_fixes` identifies the full Levi with the common stabilizer of the two flags for $l$ and $-l$. The scalar condition for the linear groups, symplectic groups, odd special orthogonal groups and unitary groups follows from `glReal_scalar`, `glComplex_scalar`, `bc_scalar` and `unitary_scalar`.
* For every `FlagPair`, `mem_nilradical_iff_lowers` identifies the radical by $(g-1)V_t(l)\subseteq V_{t-1}(l)$. This expresses trivial action on the successive quotients.
* `special_fixes` and `special_fixes_both` give the stabilizer descriptions for the even special orthogonal groups. `orthogonal_fixes` and `orthogonal_fixes_both` add the determinant-one condition for the full group precisely in the split residual plane case. `orthogonal_fixes_all_iff` proves that MAN exhausts the flag stabilizer exactly outside this exception.
* For the standard symplectic, odd special orthogonal and unitary flags, `bc_fixes` and `unitary_fixes` reduce the test to the initial spaces at the given cuts. They apply `SplitBC.LeviBlocks.flagStabilizer_iff` and `QuasiSplitUnitary.flagStabilizer_iff` to the block parabolic test.

To compare the conditions, test $XV_t(l)\subseteq V_{t+d}(l)$ on coordinate vectors. This forces $X_{ij}=0$ for $l(i)>l(j)+d$. Summing entries against any vector of $V_t(l)$ proves the converse. At $d=0$, invertibility and finite dimension upgrade inclusion to equality. Intersecting the two triangular conditions gives the diagonal blocks. At $d=-1$ apply the calculation to $X=g-1$. In the exceptional full orthogonal case the swap of the two zero axes commutes with reversal and preserves the form. It fixes both flags but has determinant $-1$, proving strictness even if the two axes are not adjacent.
