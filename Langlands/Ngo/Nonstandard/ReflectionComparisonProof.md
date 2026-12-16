# Conjugating reflections on matching rational root lines

`Langlands.Ngo.Nonstandard.reflectionComparison` proves `ReflectionComparisonStatement` from [WeylComparison](WeylComparison.md). This is the reflection step in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Definition 1.12.1 and §1.12.4, pp. 23–24 (`ngo-2010-fundamental-lemma-published`, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`). The proof below derives the compatibility of the two coroots from the conditions on sets of lines.

Write $f=\psi^*$ for `pull` from rational characters of $B$ to those of $A$, and $g=\psi_*$ for `push` in the opposite direction on cocharacters. We use lattice vectors also for their images under `ratMap`. On these vectors `pairing_rat` computes the rational pairing by the two linear extensions in its definition. Tensor induction then gives `reflection_rat` on the entire rational character space. For a root $a$ with coroot $a^\vee$, the formula is
$$
s_a(x)=x-\langle x,a^\vee\rangle a.
$$
On a rational multiple of a coroot the dual formula $y\mapsto y-\langle a,y\rangle a^\vee$ gives the same multiple of the coroot indexed by the reflection permutation. Hence it preserves the union of the coroot lines (`on_coreflection`). The equality of the two sets of coroot lines under $g$ gives `on_push`, which tests membership in this union on either side.

Take matching roots $a$ of $A$ and $b$ of $B$. Choose $u\in\mathbf Q$ with $f(b)=u a$. On the cocharacter space of $A$ put
$$
\varphi(y)=\langle a,y\rangle,\qquad c_1=a^\vee,\qquad c_2=u g^{-1}(b^\vee).
$$
Transposition gives $\langle b,g(y)\rangle=u\varphi(y)$, so $\varphi(c_1)=\varphi(c_2)=2$. Both maps $r_k(y)=y-\varphi(y)c_k$ preserve the union of the coroot lines of $A$. For $r_2$ this follows by applying $g$ and using the coreflection for $b$.

Intersect that union with $\varphi(y)=2$. The intersection contains $c_1$ and is finite (`finite_section`). Each coroot $v$ whose line meets it has $\varphi(v)\ne0$ and contributes just $(2/\varphi(v))v$. On this section $r_2$ changes the evaluation to $-2$, so $r_1 r_2$ maps the section into itself by translation by $d=2c_1-2c_2$. The points $c_1+nd$ for natural numbers $n$ must repeat. By cancellation over $\mathbf Q$ this implies $d=0$ (`translation_zero`), whence $c_1=c_2$ (`coroot_eq`).

Now $\langle f(x),c_1\rangle=u\langle x,b^\vee\rangle$. Substitution in the reflection formula yields $s_a f(x)=f(s_b x)$. This argument allows either sign of $u$ and uses no spanning assumption on the roots. The theorem quantifies over matching indices, so it also applies when the root sets are empty.
