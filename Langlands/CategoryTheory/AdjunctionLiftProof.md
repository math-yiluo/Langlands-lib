# Lifting through the comparison with algebras

In the namespace `Langlands.CategoryTheory.AdjunctionLift`, `statement`
proves [the lifting criterion](AdjunctionLift.md) with independent object
and morphism universes for all four categories. We compose right to left
and write $T=ri$ and $T'=r'i'$ for the monads of $i\dashv r$ and
$i'\dashv r'$. The proof uses only the given categorical data.

## Obtaining the presentation

Let $K=\mathrm{Monad.comparison}(a)$ for $a:i\dashv r$. An algebra map
$KX\to KY$ has underlying arrow $x:rX\to rY$. The arrow
$k=\varepsilon_Y\circ i(x):irX\to Y$ satisfies

$$
r(k)=x\circ r(\varepsilon_X)
$$

by the algebra map equation. Counit naturality at $k$ gives

$$
k\circ\varepsilon_{irX}=\varepsilon_Y\circ ir(k)
=k\circ ir(\varepsilon_X).
$$

When each $\varepsilon_X$ is a regular epimorphism,
`LiftLeftAdjoint.counitCoequalizes` makes $\varepsilon_X$ the coequalizer
of this pair. Thus `comparison_of_regular` descends $k$ to $g:X\to Y$
with $g\circ\varepsilon_X=k$. By naturality the adjuncts of $r(g)$ and
$x$ coincide, so $r(g)=x$. This proves fullness. The epimorphic counits
also imply faithfulness of $r$, hence of $K$. Conversely, for the first
part of `presentation` a faithful $r$ makes every counit epic, and
`IsRegularEpiCategory A` then gives regularity.

## Testing the comparisons

Put $m=\mathrm{mateEquiv}(a',a)(\phi_H)$. Mathlib's `mateEquiv_counit`
gives $\varepsilon_{HX}\circ i(m_X)=H\varepsilon'_X\circ\phi_{H,r'X}$.
Substituting $m=\psi_H^{-1}$ and composing with $i(\psi_{H,X})$ gives
`CounitCompat`. For the reverse implication `mate_iff_counit` tests the two
arrows by the inverse Hom adjunction and cancels $i(\psi_{H,X})$.

Similarly `unit_mateEquiv` gives
$m_{i'Y}\circ H_b\eta'_Y=r(\phi_{H,Y})\circ\eta_{H_bY}$. Substitution and
composition with $\psi_{H,i'Y}$ give `UnitCompat`. In the reverse direction
`mate_iff_unit` applies the inverse mate bijection, compares components by
the Hom adjunction, and uses `unit_mateEquiv_symm` and cancellation of
$\psi_{H,i'Y}$. Together these prove `mates`.

## Necessity and construction of the lift

Write $\sigma_H=(\psi_H i')\circ(r\phi_H)$ for $H=F,E$. The proof of
`necessity` inserts the right square of a lift at $i'Y$ and then applies
$r$ to the left square at $Y$. Componentwise this gives

$$
(\alpha T')\circ\sigma_F
= (\psi_E i')\circ(r\beta i')\circ(r\phi_F)
= \sigma_E\circ(T\alpha).
$$

For the converse, `transport_action` applies $r$ to the counit equation
and uses naturality of $\psi_H$ at $\varepsilon'_X$. It gives

$$
\psi_{H,X}\circ r(\varepsilon_{HX})=
H_b(r'\varepsilon'_X)\circ\sigma_{H,r'X}\circ T(\psi_{H,X}).
$$

Fix $X$ and put $Y=r'X$, $q=r'(\varepsilon'_X):T'Y\to Y$. The right
square prescribes the isomorphism
$x=\psi_{E,X}^{-1}\circ\alpha_Y\circ\psi_{F,X}$ on underlying objects.
To show that $x$ respects the algebra actions, `respects_action` uses
naturality of $\alpha$ at $q$ and then `Intertwines` at $Y$, giving

$$
\begin{aligned}
\alpha_Y\circ F_b(q)\circ\sigma_{F,Y}
&= E_b(q)\circ\alpha_{T'Y}\circ\sigma_{F,Y}\\
&= E_b(q)\circ\sigma_{E,Y}\circ T(\alpha_Y).
\end{aligned}
$$

Precompose with $T(\psi_{F,X})$ and use
$\alpha_Y\circ\psi_{F,X}=\psi_{E,X}\circ x$. The transport formula on
both sides and cancellation of $\psi_{E,X}$ yield
$x\circ r(\varepsilon_{FX})=r(\varepsilon_{EX})\circ T(x)$.
Thus `Monad.Algebra.isoMk` gives an isomorphism $K(FX)\simeq K(EX)$.
Full faithfulness of $K$ lifts it by `Functor.preimageIso` to
$b_X:FX\simeq EX$ satisfying the right square.

`existsUnique_iso` deduces faithfulness of $r$ from that of $K$ by
extensionality of algebra morphisms. To prove naturality of $b$, apply $r$,
postcompose with $\psi_E$ and use the right square and naturality of
$\psi_F,\psi_E,\alpha$. For the left square, apply $r$ and postcompose
with $\psi_{E,i'Y}$. By the right square the resulting equation is precisely
`Intertwines` at $Y$. Finally `unique` compares the images under $r$ of any
two proposed lifts using just the right square. This proves uniqueness for
the given comparisons. These two directions constitute `criterion`.

`existsUnique_iso_of_regular` combines the construction with the regular
counit test. `nonempty_iso a a' hF hE h` gives `Nonempty (F ≅ E)` for
`hF`, `hE` the two counit compatibilities and `h` the intertwining equation,
when `r` is faithful and all epimorphisms in `A` are regular. In
`existsUnique_iso_op` the source adjunction is the opposite of $s\dashv j$,
so the left and right adjoints there are $j^{\mathrm{op}}$ and
$s^{\mathrm{op}}$ and the compared functors are contravariant.
