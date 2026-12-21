# A change of hyperplane by a rank-one residue

Fix a pair with finite-dimensional Lie algebra $M$, and two hyperplane inclusions $i,j$ with unchanged group. Let $E$ be the complement for $i$, and $F$ that for $j$. The coefficient systems are $W$ for $i$ and $V$ for $j$. Write $A$ and $G$ for the corresponding coinduced sequence modules.

`RootString.Change` assumes a root string for $i,W$ with lowering vector $F$, together with $[F,i(H)]=2F$. It supplies a subspace $S$ contained in the image of $i$, closed under $[E,-]$ and acting trivially on $W$. An identification $W\simeq V$ carries the group action twisted by the inverse weight of $F$ to that on $V$. Each $j(a)$ has the form
$$
j(a)=i(b)+tE+z,\quad z\in S,\quad [F,i(b)]=cF,\quad [E,i(b)]=dE,
$$
where the identification carries $b+c\,\mathrm{id}$ on $W$ to $a$ on $V$.

The subspace $S$ kills $A$ by the sequence recursion. Every element annihilating $A$ also annihilates the Laurent module $B=A[F^{-1}]$. Indeed its bracket with $F$ also annihilates $A$. Induction along the nilpotent adjoint action of $F$, followed by induction on denominator degree using the localized commutator, proves the claim. Hence any $Y$ equal to $F$ modulo $S$ acts invertibly on $B$.

Assume $W$ is finite-dimensional. By `VoganRankOneLaurent` the residue followed by the coefficient identification is equivariant for $j$. Its transpose `projection` intertwines $B$ and $G$. Coordinate $n$ is the identified residue after applying $F^n$. By `VoganRankOneResidue` the kernel consists exactly of regular fractions. When $V$ is also finite-dimensional and `Separates V j F` holds, each sequence in $G$ has finite support by `VoganHyperplaneAxis`, so `exists_residues` gives surjectivity. The inclusion of regular fractions is injective by the lowering formula. This proves exactness of
$$
0\longrightarrow A\longrightarrow B\longrightarrow G\longrightarrow 0.
$$

For a compact topological group and a geometric map $s$ out of the ambient pair, assume there is a weight denominator $Y$ equal to $F$ modulo $S$ whose image acts locally nilpotently on every test module as in `NilOnTests`. `RootString.Change.derived` carries a degree $n$ derived right adjoint value for $s\circ j$ on $V$ to the same value in degree $n+1$ for $s\circ i$ on $W$. Its proof uses `Hyperplane.derived_iff` on each side and `NilOnTests.shift` on the displayed sequence. This is an internal algebraic change of polarization with the bracket, weight and nilpotence conditions explicit.
