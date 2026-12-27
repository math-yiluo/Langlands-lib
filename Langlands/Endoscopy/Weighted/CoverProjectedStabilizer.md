# Projecting a stabilizer index

This calculation isolates the kernel in the stabilizer indices used for Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146.

For a homomorphism \(q\) and subgroups \(L\le U\), `projected_index_factor` proves
\[
[U:L]=[U\cap\ker q:L\cap\ker q]\,[q(U):q(L)].
\]
Indeed, inside \(U\cap q^{-1}(q(L))\) each coset modulo \(L\) has a representative in the kernel, obtained by removing a lift in \(L\) of its image. The inclusion of kernel cosets is therefore bijective. The formula follows by multiplication of relative indices.

Let \(j:H\to G\) have image \(\ker q\). Suppose that \(T\) is closed, \(S\) is the inverse image of \(T\) by \(h\mapsto a j(h)a^{-1}\), and \(K,J\) are compact open subgroups with \(J=j^{-1}(K)\). Write \(U,V\) for the largest compact subgroups of \(T,S\). The restricted map `liftMap` pulls \(U\) back to \(V\). For this step `compact_preimage_of_level` covers a compact set by finitely many translates of \(K\), each with empty preimage or preimage a translate of \(J\). This gives compactness in one direction. Continuity gives compactness of the image in the other.

`StabilizerUnits.original_factor` applies the index formula with \(L=T\cap aKa^{-1}\) and the projection \(t\mapsto q(a^{-1}ta)\). The kernel contribution is precisely \([V:S\cap J]\), because `liftMap` takes \(V\) onto the intersection of \(U\) with the kernel and pulls \(L\) back to \(S\cap J\). The remaining index is that of `projectedLevel` in \(q(a^{-1}Ua)\).
