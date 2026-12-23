# Common products and adjoints on symmetric Hecke tests

`SymmetricAlgebraStatement` supplies two algebraic hypotheses in `HeckeEquivalenceStatement` for the actual discrete compression. The motivation is the Hecke-module formulation in Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 45–46, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, Theorem 2.5.2, pp. 34–35. This is an internal consequence about the actions used in that comparison.

Use `HeckeDiscrete` data on an affine group locally of finite type. These include the ordinary twist and trivial central subgroup in the test coordinates. Assume `HeckeLevelsStatement`, `HeckeKernelsStatement`, `SymmetricKernelsStatement`, `AdelicHeckeTestStatement`, compact-set coverage by the prescribed level groups and `LocalInvolutions`. Fix any radius and image class and any family of `TestAction` realizations on the locally symmetric tests whose group actions preserve norms.

Let $R$ denote the canonical integrated action, $M$ its compression to the corresponding closed discrete fibre, and $T_i$ the given integrated actions. For symmetric tests $f,g$ the following functions are again symmetric tests, with $dx$ the fixed adelic Haar measure.

$$
 (f*g)(y)=\int f(x)g(x^{-1}y)\,dx,\qquad
 f^*(y)=\overline{f(y^{-1})}.
$$

For each $B$ among $R,M,T_i$ one has $B(f*g)=B(f)B(g)$ and $B(f^*)=B(f)^*$. Thus the same test witnesses each product or adjoint simultaneously for every action. No trace expansion or classification assumption enters this assertion.
