# Normalized induction before separating the split action

In the orthogonal case of AGIKMS §§1.2–1.3 the inducing coefficient can be a representation of the Levi including the reflection. Its restriction to the special Levi may have two split characters. To handle both simultaneously `leviSections σ ν` keeps the action of the split exponential inside the special Levi representation $\sigma$. Its smooth functions satisfy

$$
f(hm\exp(X)n)=e^{-\nu(X)-\rho(X)}\sigma(\exp(-X))\sigma(m^{-1})f(h).
$$

Here $m$ lies in the zero Levi, $n$ in the unipotent radical, and the convention is $F(g)=f_{\rm usual}(g^{-1})$. Left translation preserves the law and the right derivatives. Continuous linear maps intertwining the special Levi actions act on sections by composition, as follows by applying the chain rule to every derivative witness. When $\sigma(\exp X)=e^{\xi(X)}I$, `SplitAction.sections_eq` identifies this subspace with smooth normalized induction for the zero Levi coefficient at $\nu+\xi$.

For the enlarged Levi coefficient $\pi$, put $D=\pi(\epsilon)$ and take $\sigma$ to be the special restriction. `Realized.leviReflection` proves stability of the section space under $f(h)\mapsto D f(\tau h)$ whenever $\nu$ is fixed. This uses the outer action on smooth functions and on each of the three factors, including conjugation of the split exponential itself, and invariance of $\rho$. `fullSections` imposes the displayed law on both charts and the relation $F(g\epsilon)=D F(g)$. Thus `Component.stable` with this reflection gives extension from one chart. `fullAction` is the left translation representation. In the scalar split case `fullSections_eq` identifies the full space with the shifted model as well.
