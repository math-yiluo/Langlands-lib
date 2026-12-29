# Central translation and stable Lie classes for a covering Levi

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, p. 151 and §5.4, pp. 152–154, adds the central term to a covering Lie vector in the construction of the group element and uses the ordinary Levi action on the covering Lie algebra in (5).

Let $H$ be the Levi and $f:P\to H$ the restriction of the ambient simply connected derived cover. `FrameLeviCover.Shift` records a rational lift $w$ and a rational summand $z$ satisfying $df(w)+z=x$, with the image of $z$ fixed by the whole ambient group scheme. `exists_shift` applies the rational splitting of `FrameLeviCover`. Write $s(u)=df(u)+z$.

## Transport of the class

`Shift.fixed` uses injectivity of the ambient Levi inclusion on tangents and its compatibility with the adjoint action. Over any field extension the scalar extension of $z$ is fixed by $H$. Over an algebraically closed field, `lift_action` decomposes each point of $H$ as an element with central ambient image times an image point of $P$. Thus for each such point its adjoint action on the image of $df$ is induced by some point of $P$.

For an algebraic closure $K$ in characteristic zero, `Shift.stable` proves that $s$ induces a bijection of the rational loci of the geometric classes of $w$ and $x$. Forward transport follows from equivariance. For a rational conjugate over $K$ of $x$, lift the conjugating action over $K$ and apply it to $w$. The resulting vector has rational image under $df$ after subtracting $z$ downstairs. Injectivity on geometric tangents forces the lifted vector to be Galois fixed, so it descends. The same injectivity over the ground field gives uniqueness.

## Ordinary Levi action

`exists_action` applies `stable_rational` to the geometric lifting property, then uses `existsUnique_action` to obtain a unique representation through the injective differential. `action` evaluates it on rational sections. `action_spec` specifies it via $df$, `action_cover` identifies restriction along $f$ with the adjoint action of $P$, and `Shift.equivariant` gives equivariance of the translated map. These results do not require every rational element of $H$ to have a rational lift.
