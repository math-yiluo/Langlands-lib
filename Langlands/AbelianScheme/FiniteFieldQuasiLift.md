# Quasi-lifts of abelian quotients over finite fields

`Langlands.AbelianScheme.FiniteFieldQuasiLiftStatement` concerns a
commutative group scheme \(P\) over a finite field \(k\) of cardinality
\(Q\) and an abelian variety \(A\) over \(k\). Let \(q:P\to A\) be a
flat surjective homomorphism locally of finite presentation whose
scheme-theoretic kernel is affine. Then some positive integer \(N\)
admits a quasi-lift over \(k\), a homomorphism \(a:A\to P\) with
\(q\circ a=[N]_A\).

One can moreover choose \(a=d\circ b\) for \(b:A\to A\) and
\(d:A\to P\) with
\[
   d\circ q=[Q^e]\circ(F_P^m-[Q^m]_P), \qquad e\ge0,\quad m>0,
\]
where \(F_P\) is the scheme \(Q\)-power Frobenius. In Lean `F` denotes
the entire iterate \(F_P^m\).

This extends the geometric assertion of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Proposition 7.5.3, printed pp. 123–124. His canonical
sequence for a smooth connected commutative algebraic group has a smooth
surjective quotient with smooth connected affine kernel. Here the
Frobenius argument also works for a general affine kernel of the indicated
quotient. Its finite type follows by base change and affineness.
The factorization records the descent of a polynomial in Frobenius
annihilating the kernel. It is useful for comparing the normalized Tate
map of the quasi-lift with an equivariant linear section. The statement
concerns the group homomorphisms themselves and leaves the comparison
on Tate modules separate.
