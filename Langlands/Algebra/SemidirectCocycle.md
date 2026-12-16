# Change of action by a nonabelian cocycle

This is the group calculation in the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 1.9.1, printed pp. 18–19, especially the diagram on p. 19 (`ngo-2010-fundamental-lemma-published`, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`). `Langlands.SemidirectCocycle` separates this calculation from the construction of the centralizer.

Let $\varphi$ be an action of $\Omega$ on $W$. Write a homomorphism $\theta\colon\Gamma\to W\rtimes_\varphi\Omega$ as $a\mapsto(w(a),o(a))$. The action `projected θ` is $p(a)=\varphi(o(a))$. The action `twisted θ` is $t(a)=\operatorname{Int}(w(a))p(a)$, the conjugation action of $\theta(a)$ on the normal copy of $W$. Indeed, multiplying $\theta(a)(v,1)$ gives $(w(a)p(a)v,o(a))$, which is $(t(a)v,1)\theta(a)$.

The lemma `cocycle` takes the first coordinate of multiplicativity to obtain
$$w(ab)=w(a)\,p(a)(w(b)).$$
The isomorphism `untwist θ` sends $(v,a)$ in $W\rtimes_t\Gamma$ to $(v w(a),a)$ in $W\rtimes_p\Gamma$. Its inverse multiplies on the right by $w(a)^{-1}$. In the product of two images the inverse in $t(a)$ cancels the first factor of $w(ab)$, giving the multiplication law. These constructions require no injectivity of $o$, and $w$ can be nontrivial even on $\ker o$.

Suppose $\Gamma$ acts on $U$ by $\psi$ and $i\colon U\to W$ intertwines $\psi$ with $t$. The homomorphism `transfer θ i h` first applies $i$ to the normal coordinate, then applies `untwist θ`. `TransferStatement` asserts that it restricts to $i$, induces the identity on $\Gamma$, and has first coordinate $i(u) w(a)$. It also states that the map is characterized by the quotient coordinate together with its composite with `ambient θ`, which sends $(v,a)$ to $(v,o(a))$. That composite must send $(u,a)$ to $(i(u),1)\theta(a)$. The final assertion says that the transfer is injective if and only if $i$ is. The characterization and injectivity criterion are consequences of the coordinates, included to make the construction reusable.

For Ngô's calculation the groups $U,W,\Gamma,\Omega$ are $W_H,W,\pi_0(\kappa),\operatorname{Out}(G)$ respectively. The choice of $\theta$, the intertwining for the Weyl inclusion and the comparison of the two torus actions are separate geometric and root datum inputs. This module constructs the change of action and states the properties of the resulting map for arbitrary groups.
