# The compact Cartan Casimir in real directions

`realCartanTraceForm` restricts the defining representation's real trace pairing to the Cartan subalgebra. The nondegeneracy theorem uses separation by the trace pairing on a Cartan and symmetry of the form.

`compactCartanCasimir_eq_sum_realTraceDual` computes the quadratic term of `CompactCartanRadialCasimir` using a real basis and its trace dual. The formula follows from extending the real basis to the complex Cartan. The complex trace form agrees with the real trace form on embedded real vectors, so the real dual basis extends to the complex dual basis. Basis independence of `casimirImage` gives the stated sum of products.
