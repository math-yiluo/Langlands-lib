# Descent of the Kostant pair from a square root

`Langlands.Ngo.kostantSquareRoot` proves `KostantSquareRootStatement`.
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §2.2.3 and Lemma 2.2.5, pp. 31–32, uses the cocharacter
and the squaring map to descend the Kostant section. Here the section
$\epsilon$, the characteristic map $\chi$, the cocharacter $\lambda$
and their compatibility laws are the data of `Hitchin.SquareAction`.
Fix $\theta:L\otimes L\cong D$ and a section $a$ of the twist $N$ of
$C$ by $D$. Write $M$ for the corresponding twist of $V$.

## Constructing the left torsor

Use `scalarTwist` to twist $G$ by $L$ for the dilation
$g\mapsto g\lambda(r)^{-1}$. Left multiplication commutes with this
right translation, so it acts on the twist $P$. For a frame $e$ of
$L$ over a test scheme and a point $x$ of $P$, write $g_e(x)$ for its
group coordinate. For $r=\operatorname{ratio}(e,e')$ one has
\[
  g_{e'}(x)=g_e(x)\lambda(r)^{-1}.
\]
Consequently $g_e(y)g_e(x)^{-1}$ is independent of $e$ and is natural
under restriction. `LineFrame.existsUnique_descend` glues these products
to a group element on the test scheme. In every frame it is the unique
left translate sending $x$ to $y$. This proves that the shear map is an
isomorphism by `ModObj.isIso_leftSMul_iff`.

`LineTwist.chartIso` identifies the projection over each trivializing
open with the base change of $G\to S$. Flatness and local finite
presentation therefore pass to $P\to S$. The point $p_e$ with coordinate
$1$ is natural in the framed test and satisfies $p_{e'}=\lambda(r)p_e$,
as seen in the $e'$ chart. The local frames supply such a point above
each point of $S$, proving surjectivity. This gives the fppf torsor.

## Gluing the field

Let $e^2$ denote the frame of $D$ induced by $e$ and $\theta$. For a
point $p$ of $P$ define the field coordinate in this frame by
\[
  v_e(p)=g_e(p)\cdot\epsilon(a_{e^2}).
\]
This rule commutes with pullback by `LineFrame.square_restrict` and
naturality of charts. By `LineFrame.square_ratio`, the parameter in the
new frame is $r^2\cdot a_{e^2}$. The principal square formula gives
\[
  v_{e'}(p)
  = (g_e(p)\lambda(r)^{-1})\cdot
      \bigl(\lambda(r)\cdot(r^2\cdot\epsilon(a_{e^2}))\bigr)
  = r^2\cdot v_e(p),
\]
where the last step uses commutation of the group action and dilation.
Thus applying the inverse $M$ chart to $v_e(p)$ gives a point independent
of $e$. A second application of `LineFrame.existsUnique_descend` gives
$\phi:P\to M$. The action in a chart is left multiplication on the group
coordinate, so $\phi$ is equivariant. Its value at $p_e$ has coordinate
$\epsilon(a_{e^2})$.

## Characteristic and the field open

In the same charts, $G$-invariance of $\chi$ and
$\chi\circ\epsilon=\mathrm{id}$ identify the twisted characteristic of
$\phi$ with the pullback of $a$ to $P$. `HiggsPair.characteristic_fac`
and cancellation of the epimorphism $P\to S$ give equality on $S$.

Let $O$ be a dilation-stable open containing the image of $\epsilon$.
For each $s\in S$ take the distinguished point in a local frame around
$s$. By `LineTwist.preimage_twistOpen` its field lies in the twist of
$O$, since its field coordinate belongs to the section image. These
points witness membership of every $s$ in the image defining
`HiggsPair.fieldOpen`. This proves that the open is all of $S$ without
requiring $G$-stability of $O$.
