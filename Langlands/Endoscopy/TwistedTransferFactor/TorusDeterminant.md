# Separating the moving toral determinant

Let $i:T\to V$ be an injection of finite-dimensional vector spaces over a field $F$, intertwining $b$ on $T$ with $a$ on $V$. Suppose $\ker(1-a)\subseteq i(T)$. Write $m(a)$ for the determinant of $1-a$ modulo its kernel and likewise for $b$. For $n=\dim(V/i(T))$ and $d=\det(a-1\mid V/i(T))$, `TorusDeterminantStatement` asserts $m(a)=m(b)(-1)^n d$ and $v(m(a))=v(m(b))v(d)$ for every real absolute value $v$ on $F$.

The intended subspace is the Lie algebra of the full ambient torus $T_\delta$ in KS §3.3. The endomorphism `TorusDeterminant.displacement` uses the sign of the first source determinant in §4.5. By contrast, `SimultaneousTransfer.movingDet` uses $1-a$ and divides out just the fixed space. The subspace term measures exactly which directions this leaves in the determinant. The statement is linear algebra and makes no regularity or semisimplicity assumption. Even if $a-1$ on the quotient has a kernel, the induced sequence after factoring out the first two fixed spaces is exact.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 p. 28 for the ambient torus and §4.5 p. 46 for the discriminant on its Lie quotient, compared here with the fixed-space convention.
