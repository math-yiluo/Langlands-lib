# Rational classes in a stable orbit

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.5.1, printed p. 14, uses the Kostant representative $x=\epsilon(a)$ in a regular semisimple fibre. `Langlands.Endoscopy.StableOrbit.ParametrizationStatement` isolates the group action argument. This file states the parametrization.

Let $\Gamma$ be a group with a topology. It acts by automorphisms on $G$ and on the set $X$ compatibly with the left $G$-action, so $\sigma(gx)=(\sigma g)(\sigma x)$. Fix $x\in X^\Gamma$ and put $I=\operatorname{Stab}_G(x)$. Assume every map $\sigma\mapsto\sigma g$ is locally constant. The set `RationalClasses G x` is the quotient of $(Gx)^\Gamma$ by $G^\Gamma$. The word rational refers here to fixed points.

`LocallyConstantH1 Γ G` is the subtype of `TwistedConjugacy.H1 Γ G` consisting of classes admitting a locally constant representative. This is the continuity condition for discrete coefficients. We use the same change of cochain $z'_\sigma=b^{-1}z_\sigma\sigma(b)$ for both groups. `Kernel G x` is the fibre of the map induced by $I\hookrightarrow G$ over the neutral class, restricted to locally constant classes. Equality in the ambient pointed set is tested in `TwistedConjugacy.H1`.

The statement asks for a bijection from `RationalClasses G x` to `Kernel G x` sending the class of every rational $gx$ to the class of $g^{-1}\sigma(g)$. In particular $g=1$ fixes its value at the base point. This convention agrees with the boundary of $g^{-1}$ in `TwistedConjugacy`. The formula is meaningful for any compatible action. Rationality makes this cocycle stabilizer-valued, and the identity $z_{\sigma\tau}=z_\sigma\sigma(z_\tau)$ follows from the product rule for the action.

For the Lie algebra application one still needs the identification of the geometric fibre with a single orbit, descent of rational points, and the identification of $I$ with the regular centralizer. The torsor classes of §1.5.2 include points outside the neutral fibre and are a separate comparison.
