# Geometric orbits over the completed unramified field

Let $G$ be an affine group of finite type over a nonarchimedean local field $F$, acting on a separated $F$-scheme $Z$. Let $x,y\in Z(F)$ and fix an identification of the stabilizer of $x$ with a torus over $F$. Write $L$ for the completion of the maximal unramified extension and let $K$ be any separably closed extension of $F$ in the same universe.

`Langlands.Ngo.Counting.CompletedOrbitStatement` asserts that $x$ and $y$ are in the same $G(K)$-orbit if and only if they are in the same $G(L)$-orbit. For every $p\in G(K)$ and $g\in G(L)$ with $px=gx=y$ in their respective fields, and any $h,d\in G(F)$ with $hx=x$, it also asserts
$$d=php^{-1}\text{ over }K\quad\Longleftrightarrow\quad d=ghg^{-1}\text{ over }L.$$
The transporter $g$ can be arbitrary, with no Frobenius periodicity requirement. No embedding of either extension into the other is part of the statement.

This is an internal step in the comparison of the stable orbit and its centralizers with the completed action for Ngô, §§1.7 and 8.2.4–5. It addresses the orbit and conjugation identities in `Nonstandard.ReductiveLieOrbit.PicardData` for the adjoint action. It imposes no integral lattice condition and makes no assertion about measures.
