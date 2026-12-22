# The open-cell unit of induction followed by opposite Jacquet restriction

Keep the setting of `Langlands.Representation.Aubert.General.OppositeCellClasses`: a
semidirect decomposition \(P=MN\) of a subgroup \(P\) of a locally compact
nonarchimedean group \(G\), with \(N\) closed, and a closed subgroup \(U\) normalized by
\(M\) with \(P\cap U=\{1\}\). Assume the Levi projection \(P\to M\) is continuous, the
compact open subgroups \(K\) with \(K=(K\cap P)(K\cap U)\) (`IsOppositeCellLevel P U K`)
are cofinal, and the normalized induction and Jacquet characters satisfy the opposite
modulus balance. Fix a regular Haar measure \(\mu\) on \(U\).

## The unit

`oppositeCellUnit` is the natural transformation
\[
  \mathrm{id} \longrightarrow r_U \circ i_P
\]
on smooth representations of \(M\) (normalized induction from \(P\), then normalized
Jacquet restriction along \(U\)) whose component at \(A\) is the volume-normalized
open-cell class map [`oppositeCellClassIntertwining`](OppositeCellIntertwining.md).
At a vector \(t\) fixed by \(P\cap K\)
for a factored compact open level \(K\), its value is
\(\mu(K\cap U)^{-1}\) times the class of the section \(f_{K,t}\) supported on \(PK\) with
value \(t\) at the identity (`oppositeCellUnit_app_apply`).

Naturality reduces to the fact that induction of a morphism \(\varphi\) carries
\(f_{K,t}\) to \(f_{K,\varphi(t)}\) (`map_cellFunction`); morphisms commute with the
normalized inducing action (`hom_inducingRepresentation`) and so preserve
\(P\cap K\)-fixed vectors (`hom_mem_fixed_conjOpenSubgroup`).

## Its range on the open cell

`oppositeCellUnit_range`: when \(P\backslash G\) is compact, the \(U\)-Jacquet class of every
induced function \(f\) whose support lies in the open cell \(PU\) is the image of a vector
under the unit.

The proof runs as follows.

1. `exists_oppositeCellDecomposition`. Let \(W\) be an open subgroup under which \(f\) is
   right invariant. For each \(x\in G\) choose a factored compact open level \(C_x\) with
   \(x^{-1}C_x x\subseteq W\), so \(f(lx)=f(x)\) for \(l\in C_x\). The projected support of
   \(f\) in \(P\backslash G\) is closed, hence compact. It is covered by the open sets
   \(P\backslash P C_v v\) for \(v\in U\), so finitely many \(v\in t\) suffice. A factored
   level \(L\) below all the \(C_v\) with \(v\in t\) is then chosen. Every \(x\in U\) with
   \(f(x)\neq 0\) has the form \(x=wv\) with \(v\in t\) and \(w\in C_v\), since \(P\cap U\) is
   trivial. So \(f\) is left \(L\)-invariant at \(x\). Such \(x\) also meet only finitely
   many right cosets \(Lx\), because the compact sets \(C_v v\) have finite image in the
   discrete space \(L\backslash G\). One representative from each coset gives a finite
   set \(T\subseteq U\). Its points lie in distinct cosets \(Lx\), \(f\) is supported in
   \(\bigcup_{x\in T}PLx\), and \(f\) is left \(L\)-invariant at each \(x\in T\).
2. `eq_sum_translate_cellFunction`. Such an \(f\) is the finite sum
   \(f=\sum_{x\in T} x^{-1}\cdot f_{L,f(x)}\) of right translates of open-cell sections.
   The value \(f(x)\) is fixed by \(P\cap L\) (`eval_mem_fixed_of_forall_mul`). Two cells
   \(PLx\) and \(PLy\) with \(x,y\in T\) meet only when \(x=y\), because \(L\) factors and
   \(P\cap U=\{1\}\).
3. The translates by \(x^{-1}\in U\) have the same \(U\)-coinvariant class (the character
   of the Jacquet module is trivial on \(U\)). Hence the class of \(f\) is the image of
   \(\mu(L\cap U)\sum_{x\in T}f(x)\).

## Context

When \(U\) is the unipotent radical opposite to \(N\), this is the contribution of the
open double coset \(PU\) to the geometric lemma of Bernstein and Zelevinsky
(*Induced representations of reductive p-adic groups. I*, Ann. Sci. ÉNS 10 (1977))
for \(r_U\circ i_P\). The same normalized open-cell sections occur in Renard's
proof of the second adjunction,
`renard-2026-representations-groupes-reductifs-padiques`, VI.9.6, printed pp. 201–205.
