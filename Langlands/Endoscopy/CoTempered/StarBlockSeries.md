# Refinement with two endpoint blocks

Consider a finite filtration of a complex representation. Two distinct grades have specified composition series. Either all remaining grades vanish, with an empty middle index type, or one further grade has a specified composition series and all other grades vanish. The series for the further grade is indexed by pairs $(x,k)$ with $k$ in a finite set of size depending on $x$.

`StarBlockSeriesStatement` gives a composition series of the entire representation with precisely these factors up to permutation. The outer indices `none` and `some none` denote the endpoint blocks. Each middle block $x$ has index `some (some x)`. Every block may have its own length including zero. The order of the grades in the filtration is unrestricted.

This is a formal refinement for the derivative calculation with segment induction in AGIKMS §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176. The residual representation in an endpoint grade may itself be induced and have several simple factors.
