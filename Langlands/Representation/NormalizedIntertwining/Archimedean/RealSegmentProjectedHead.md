# Detecting the simple quotient in a central summand

`realSegmentProjectedHead` formalizes the multiplicity argument following (8) and (9) in Mœglin–Waldspurger, §I.7, p. 628. It is an abstract implication about real general linear pair modules. The embedding and compact multiplicity in that argument are inputs.

Let $A$ be the central summand of $H$ at $\chi$, and let $Y$ be a subquotient of $H$ with character $\chi$. Suppose $\pi:Y\to L$ is an intertwining surjection onto a simple module, with every proper stable subspace of $Y$ in its kernel. Suppose also that $i:L\to A$ intertwines the actions and some compact representation $V$ maps nontrivially to $L$, with every compact map from $V$ to $A$ landing in $i(L)$. Then $\pi$ is bijective. `realSegmentIsotypicWitness_of_one` proves the compact condition when $i$ is injective and $\dim\operatorname{Hom}_K(V,A)=1$, since every compact map is then a multiple of the given composite.

Write the subquotient as $W\hookrightarrow H$ and $q:W\twoheadrightarrow Y$. Let $p:W\to A$ be projection after inclusion. The central element realizing the projection acts as one on $Y$, giving $\ker p\subseteq\ker q$. Compact semisimplicity gives compact sections of $q$ and $\pi$. Lift the given compact map $V\to L$ through the two sections. Projecting the result by $p$ lands in $i(L)$, so there is a vector $w$ with $p(w)=i(l)$ and $\pi q(w)\ne0$.

Now $q(p^{-1}(i(L)))$ is stable and contains $q(w)$, hence equals $Y$. The stable subspace $i^{-1}(p(\ker(\pi q)))$ of $L$ omits $l$ by the kernel inclusion, so is zero. For $y\in\ker\pi$, take a lift $x$ with $p(x)=i(a)$. Then $a$ lies in that zero subspace. The kernel inclusion gives $y=q(x)=0$. This proof does not require simplicity of $A$.
