# Exactness of the complex-vector-space sheaf of a holomorphic module

The functor `complexAnalyticModuleToComplexSheaf` regards a holomorphic
module on the complex points of a scheme over \(\mathbb C\) as a sheaf of
complex vector spaces. A complex scalar acts by the corresponding constant
holomorphic function. Forgetting the complex scalar action gives the
underlying abelian sheaf of the holomorphic module. Exactness for modules
over a sheaf of rings is detected on their underlying abelian sheaves.
The functor forgetting complex scalars on sheaves is faithful and preserves
finite limits and colimits. For colimits the proof uses the adjunction
between forgetting scalars and coinduction, lifted to the sheaf categories
using sheafification. Thus the original functor preserves and reflects
exactness and preserves kernels and cokernels. Its map on global sections
has the same underlying function as evaluation of the holomorphic module
morphism on the largest open.

`ComplexAnalyticModuleCohomologyStabilizationStatement` applies the
cohomology stabilization in Serre's proof of Lemme 8 to any sequence of
holomorphic modules with the corresponding finiteness and vanishing
hypotheses. The proof transports the vanishing hypotheses through the
kernel and cokernel comparison isomorphisms, applies
`projectiveHyperplaneCohomologyStabilization` to the associated vector-space
sheaves, and uses the global section identification to obtain surjectivity
onto sections of the holomorphic module cokernel.

Serre's multiplication maps and the corresponding short exact sequences
appear in *Géométrie algébrique et géométrie analytique*, n° 16, proof of
Lemme 8, sequences (5)–(8). The detection of exactness on the underlying
abelian sheaves is the correspondence in Stacks Project, Tag 03DA.
