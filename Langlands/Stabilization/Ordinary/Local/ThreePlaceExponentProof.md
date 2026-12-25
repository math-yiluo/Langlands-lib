# Vanishing by a regular arithmetic progression

`Langlands.Stabilization.Ordinary.Local.threePlaceExponent` proves
`ThreePlaceExponentStatement`, a variant of the three-place argument in
Arthur, *A stable trace formula III*, Lemma 8.1, pp. 122–124.

Set $U=A^3\times B$ and $H=\overline S$. Openness gives
$U\cap H\subset\overline{U\cap S}$, so continuity extends the sum identity
to $U\cap H$. Choose $(u,v,w,r)\in H$ with $r\in B$ and put $a=u+v+w$.
Adding the two allowed coordinate differences gives
$(y,z,a-y-z,r)\in H$ for all $y,z$.

Fix $x\in A$ and write $d=x-(-x)$. The lemma `regularProgression` chooses
$b$ such that $p_k=b+kd$ and $t_k=a-x-p_k$ both lie in $A$ for $0\le k\le N$.
For each $k$ the condition is open and dense by translation and reflection.
The proof intersects these sets by induction.

For $k<N$, the triples $(x,p_k,t_k)$ and $(-x,p_{k+1},t_k)$ have sum $a$.
Subtracting their identities at $r$ and using oddness gives
$e(p_{k+1})-e(p_k)=2e(x)$. Induction gives $e(p_N)-e(p_0)=2Ne(x)$.
On the other hand, subtracting the first coordinate difference at $Nd$ from
$(Nd,0,0,0)$ gives $(0,Nd,0,0)\in H$. Adding this to $(x,p_0,t_0,r)$
and comparing the two identities gives $e(p_N)=e(p_0)$. Since $N>0$,
cancellation in $\mathbb C$ yields $e(x)=0$.
