# Normalizing the tensor isomorphism in degree one

`Langlands.Endoscopy.LocalDuality.finiteTensor` proves
[`FiniteTensorStatement`](FiniteTensor.md) from `FreeTensorCupStatement` and
`NormZeroCocycleStatement`. Write \(q:D\to D_G\) for the integral coinvariant
projection, \(T=(D_G)_{\rm tors}\), and \(N x=\sum_{g\in G}gx\). For a
representative \(a\) of the Tate class \(\alpha\) and \(Nx=0\), write
\[
 z_{a,x}(g)=\sum_{t\in G} a(g,t)\otimes gt x.
\]
The second hypothesis makes this a cocycle. The proof first bounds the size
of the target and then shows that its class determines \(q(x)\), even if
one changes \(a\).

## Bounding the size of the target

The lattice is free of finite rank over the lifted integers. Restricting
scalars gives the same properties over \(\mathbb Z\). Thus \(D_G\) is
finitely generated, and `Module.finite_of_fg_torsion` gives finiteness of
\(T\). The norm descends along \(q\) and takes values in the torsion-free
module \(D\), so every lift of a torsion class has norm zero. In the other
direction \(q(Nx)=|G|q(x)\), so \(Nx=0\) implies \(q(x)\in T\).

`cover_minus_one` uses `Langlands.Tate.minusOneShortComplexIso` and
`ShortComplex.moduleCatHomologyIso` to present \(\widehat H^{-1}(G,D)\)
as the norm kernel modulo the image of the group homology differential
\(d_{10}\). Choose one lift in \(D\) of each element of \(T\) and take its
class in this presentation. This gives a surjection. Indeed, any norm-zero
\(x\) differs from the chosen lift of \(q(x)\) by an integral linear
combination of \(gv-v\). Such a combination lies in the span over the lifted
integers, which `groupHomology.range_d₁₀_eq_coinvariantsKer` identifies
with the image of \(d_{10}\).

Compose this surjection with the free tensor cup at degree \(-1\) and the
comparison of Tate and ordinary cohomology in degree one. The result proves
finiteness of \(H^1(G,A\otimes D)\) and bounds its cardinality by \(|T|\).

## Detecting the coinvariant by evaluation

For a dual cocycle \(b\), write \(C_g=1\otimes b(g)\) for contraction into
\(A\). On pure tensors the dual cocycle law gives
\[
 C_{gh}(g w)=C_g(g w)+g C_h(w),
\]
and addition extends this identity to every tensor. If \(z-z'=dv\), then
\(k(g)=-C_g(gv)\) satisfies
\[
 dk(g,h)=C_g(g(hv-v))=C_g(g z(h))-C_g(g z'(h)).
\]
Thus `evaluation_eq` shows that equal classes of tensor cocycles have equal
evaluation classes. Applying `NormZeroCocycleStatement` to \(z_{a,x}\) and
\(z_{a',y}\) with \([a]=[a']=\alpha\) now gives
\[
 [z_{a,x}]=[z_{a',y}]\quad\Longrightarrow\quad
 s_b(x)\alpha=s_b(y)\alpha,\qquad s_b(x)=-\sum_g b(g)(x).
\]

Take any character \(\chi:D_G\to\mathbb Q/\mathbb Z\). Projectivity of
\(D\) lifts \(\chi q\) through \(\mathbb Q\to\mathbb Q/\mathbb Z\) to an
additive \(L:D\to\mathbb Q\). Invariance modulo \(\mathbb Z\) makes
\(b(g)(v)=L(g^{-1}v)-L(v)\) integral. `dual_of_lift` checks linearity and
the dual cocycle law by embedding the lifted integers into \(\mathbb Q\).
Inversion permutes \(G\), so \(Nx=0\) gives \(s_b(x)=|G|L(x)\).

The difference \(s_b(x)-s_b(y)\) kills \(\alpha\), hence also its
restriction to the full subgroup. By `IsTateClass` that restriction has
order \(|G|\). The difference is therefore a multiple of \(|G|\), so
\(L(x)-L(y)\) is integral. This proves \(\chi(q(x)-q(y))=0\) for every
character. Mathlib's `CharacterModule.eq_zero_of_character_apply` yields
\(q(x)=q(y)\), as required in `detect`.

## Independence of choices and additivity

Fix \(a\) and lifts \(r(\xi)\) of the elements of \(T\). The function
\(F(\xi)=[z_{a,r(\xi)}]\) is injective by `detect`, hence bijective by
the size bound. For any other representative \(a'\) and any lift \(x\) of
\(\xi\), surjectivity writes \([z_{a',x}]=F(\eta)\). Applying `detect`
again forces \(\eta=\xi\). This proves the formula for all choices.
In particular we may use \(r(\xi)+r(\eta)\) as a lift of \(\xi+\eta\).
The cochain is additive in that lift, so \(F\) is an additive equivalence.
Every equivalence satisfying the formula agrees with \(F\) on the chosen
representatives, which proves uniqueness.
