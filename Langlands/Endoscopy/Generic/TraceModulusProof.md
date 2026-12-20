# The commutator trace form

`traceModulus` proves `TraceModulusStatement`. Write $X=i(x)$, $Y=i(y)$
and $Z=i(z)$. The trilinear form used in `isometryModulus` is

$$\omega(x,y,z)=T((XY-YX)Z).$$

Cyclicity of $T$ gives $\omega(x,y,y)=0$. The action on each argument
intertwines with multiplication by $\rho(g)$, so the product in the
trace also intertwines. Moving the inverse of $\rho(g)$ around the trace
then proves invariance.

The proof checks nondegeneracy on the skew space directly. For arbitrary
$c\in A$, put $w=b^{-1}\sigma(c)b$. Applying $\sigma$ to $bw=\sigma(c)b$
and using either sign of $\sigma(b)$ gives $\sigma(w)b=bc$. Thus $c-w$ is
skew. For skew $a$, one has
$\sigma(w)\sigma(a)b=-\sigma(w)ba=-bca$.
Hence $\sigma(w)\sigma(a)$ is conjugate to $-ca$ by $b$. Using
$T\circ\sigma=T$ and cyclicity gives

$$T(aw)=T(\sigma(w)\sigma(a))=T(-ca)=-T(ac).$$

If $a$ pairs to zero with every skew element, testing against $c-w$ gives
$2T(ac)=0$. Characteristic zero and nondegeneracy on $A$ imply $a=0$.

The commutator of two skew elements is skew by direct multiplication.
The restriction result therefore identifies the radical of
$\omega(x,-,-)$ with the kernel of the commutator map. The quotient by
this kernel is linearly equivalent to the range. Thus `isometryModulus`
gives `OrbitModulus` with exponent the rank of $y\mapsto XY-YX$ on $V$.
The existence of elements carrying $x$ to $t^2x$ for every $t\in F^\times$
is a hypothesis of this calculation.
