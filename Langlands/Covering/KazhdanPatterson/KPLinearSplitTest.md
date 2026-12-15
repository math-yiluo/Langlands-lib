# Products of smooth archimedean tests

`KPArchFactors` records two maps on the infinite adelic general linear group
that are smooth in mixed coordinates, fix one, and satisfy $p(g)q(g)=g$.
`KPArchFactors.test` takes smooth compactly supported kernels $\phi,\psi$
to the kernel $g\mapsto\phi(p(g))\psi(q(g))$. Smoothness follows by
composition and multiplication. The product of the original topological
supports is compact and contains the support of the new function by the
factorization identity. No properness of the individual maps is needed.

`KPArchBump` consists of nonnegative real-valued kernels, viewed as complex
functions, that are nonzero at one. `KPArchFactors.bump` preserves these
properties. `exists_kpArchBump` obtains such a kernel in any identity
neighborhood. In mixed coordinates choose a compact neighborhood inside
the given one, realize its interior as the support of a nonnegative smooth
function, and pull the function back to the infinite group.

This internal construction allows one factor of a product test to vary
while a complementary test stays fixed, as needed for a scalar condition
on part of the archimedean variables.
