# Regrouping the geometric sum on regular support

The regular geometric sum in Kottwitz (Invent. Math. 108 (1992),
§§4–5) groups rational conjugacy classes by rational stable class
and then by ordinary adelic class. `regularGeometricFiberTerm`
multiplies the geometric term at a lift by the cardinality of
the rational conjugacy classes with its two ordinary adelic
components.

The proof uses the auxiliary regular support hypothesis to restrict
the finite geometric sum to regular representatives. The transported
measures compare each representative's term with the term at the
chosen lift. A nonzero term supplies a conjugate on which the orbital
test is nonzero. Conjugacy preserves this property, so the cover of
the original geometric expansion and distinctness of its representatives
give a bijection from the fiber of the finite list to the rational
conjugacy classes in that adelic class. This also shows that the
weighted terms have finite support.

`harrisKottwitzRegularGeometricSide_of_card` applies this regrouping
and the reference covolume factorization. It takes as input the
identification of the cardinality with the relative Hasse multiplicity
at a stably conjugate reference.

`HarrisKottwitzRegularAdelicRegrouping` gives the regrouping with rational lifts and the relative Hasse multiplicity as explicit inputs.
