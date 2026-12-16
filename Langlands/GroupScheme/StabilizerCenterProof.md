# Pullback and uniqueness of the centre map

`Langlands.GroupScheme.ActionStabilizer.stabilizerCenter` proves
[`StabilizerCenterStatement`](StabilizerCenter.md). Let $G/S$ act on $X/S$
by $b$, let $z:Z\to G$ represent the scheme-theoretic centre, and assume
`center G ≤ b.kernel`. Write $i:I\to G_X$ for the universal stabilizer
inclusion. The centre fixes the tautological point, so `centerToStabilizer`
is the factor $c:Z_X\to I$ constructed by the universal property of the
represented subgroup. Applying `factorHom_comp` gives $i\circ c=z_X$
in `centerToStabilizer_comp`.

For any family $x:T\to X$ over $S$, write $p_x^H:x^*H_X\simeq H_T$
for the comparison of pullbacks of an $S$-group scheme $H$. The map over
$T$ and the inclusion of its target are
$$
c_x=x^*c\circ(p_x^Z)^{-1},\qquad i_x=p_x^G\circ x^*i.
$$
In `centerToFibre_comp`, pulling back the universal equation gives
$i_x\circ c_x=p_x^G\circ x^*z_X\circ(p_x^Z)^{-1}=z_T$ by naturality of the
comparison. If $f$ is another factor, cancelling $p_x^G$ gives
$x^*i\circ f=x^*i\circ c_x$. The base change of $i$ still represents a
subgroup functor, so its `hom_ext` gives $f=c_x$. The converse follows
by substitution. This proves `centerToFibre_unique` for arbitrary $T$.

For $a:U\to T$ over $S$, `centerToFibre_naturality` compares $a^*c_x$
with $c_{x\circ a}$. Naturality moves the comparison
$a^*x^*I\simeq(x\circ a)^*I$ past the pullback of $c$. It remains to
identify the two maps from $a^*Z_T$ to $(x\circ a)^*Z_X$. The private
lemma `map_inv_comp_pullbackComparison` postcomposes both with
$p_{x\circ a}^Z$ and applies `Descent.pullbackComparison_assoc`.
Cancelling inverse comparisons reduces each composite to the canonical
map $a^*Z_T\to Z_U$.

For the adjoint action, once the kernel hypothesis is supplied, this
construction gives the centre map to a centralizer used in Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, §2.3, Corollaire 2.3.2,
p. 32 (`ngo-2010-fundamental-lemma-published`, `Published - IHES 111 (2010).pdf`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The corollary's surjectivity on connected components is a separate assertion.
