# Eliminating the lowering operators

`filteredWhittakerGeneration` proves `FilteredWhittakerGeneration`.
Write \(C_r(m)\) for the subspace of \(F_m\) on which
\(N_j v\in F_{m-w_j-1}\) for every \(j\ge r\). Thus \(C_n(m)=F_m\).
For \(m>0\) the detection hypothesis gives \(C_0(m)\subset F_{m-1}\).

Fix \(i\) and abbreviate \(C_{i+1}(m)\) to \(C(m)\). Both \(N_i\)
and \(T_i\) preserve the extra conditions in \(C\), with the prescribed
changes of degree. For \(j>i\), commute \(N_j\) past \(N_i\).
`bracket_mem_of_span` puts the resulting commutator in the required
lower degree using the conditions on \(N_k\) for \(k>j\). Commuting
\(N_j\) past \(T_i\) instead works by the assumed off-diagonal relation.

## Inverting a shifted operator

Put \(N=N_i,\ T=T_i,\ w=w_i\). For any \(v\in C(m)\) and integer
\(a\ge1\), `solve_raising` finds \(u\in C(m)\) with
\[
 (aI+TN)u-v\in F_{m-1}.
\]
For \(m<0\) take zero. In degree \(m-w\), solve the problem for \(Nv\)
and \(a+1\), obtaining \(y\). The diagonal commutator identity gives
\[
 ay+NTy-Nv =
 ((a+1)y+TNy-Nv)+(NTy-TNy-y)\in F_{m-w-1}.
\]
Applying \(T\) to this error gives an element of \(F_{m-1}\). Now
\(u=(v-Ty)/a\) has the required property since its error is
\(-T(ay+NTy-Nv)/a\). Lean inducts on a natural number strictly above
the current degree, which decreases at the recursive call.

## Generating each degree

Assume \(m>0\) and every smaller degree is contained in \(S\).
Starting from \(C_0(m)\subset S\), prove \(C_{i+1}(m)\subset S\)
from \(C_i(m)\subset S\). For \(v\in C_{i+1}(m)\), solve the equation
above for \(Nv\) with \(a=1\). Its solution \(u\in C_{i+1}(m-w)\)
belongs to \(S\) by the degree induction. The two errors
\[
 u+TNu-Nv,\qquad NTu-TNu-u
\]
belong to \(F_{m-w-1}\), so their negative sum \(N(v-Tu)\) does too.
This puts \(v-Tu\) in \(C_i(m)\) since \(Tu\) satisfies the conditions
for indices greater than \(i\). Thus \(v=(v-Tu)+Tu\in S\) by stability
under \(T\). At \(i+1=n\) this yields \(F_m\subset S\), completing
the induction from the assumed inclusion \(F_0\subset S\).
