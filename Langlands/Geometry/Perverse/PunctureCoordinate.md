# A coordinate and character at a finite point

Given a finite point $d$ of the affine line over $k$, take its residue field
$E$. The morphism $\operatorname{Spec} E\to\operatorname{Spec} k$ is finite,
étale by perfection, and surjective. In `translatedLineMap`, translation on
the line over $E$ by the coordinate of the residue-field point is followed by
the usual map of affine spaces. Translation is invertible and this composite
still gives a cartesian square over the field extension. Its restriction to
the zero section is exactly the original residue-field point. Thus in
`translatedPuncture` every point outside the standard punctured open maps to
$d$.

If $|E|>2$, `existsKummerCharacter` takes $n=|E^\times|>1$. Cyclicity of the
unit group supplies a primitive $n$th root in $E$. A primitive $n$th root in
$\overline{\mathbf Q}_\ell$ defines an additive character of $\mathbf Z/n$
whose value at $1$ is that root, hence a nontrivial character.
