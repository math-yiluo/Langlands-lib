# Recovering a cocharacter from its leading terms

`cyclicLeadingTerm` starts with the identities

$$
N(s-1)=(s-1)N=0,\qquad W(s-1)=(s-1)W=N-n.
$$

The geometric sum gives the first. For the second, the finite sum defining
$W$ commutes with $s$. Induction before imposing $s^n=1$ gives
$W(s-1)=N+(s^n-1)-ns^n$. Consequently $Nx=0$ gives
$nx=(s-1)(-Wx)$, and conversely any positive multiple of $x$ in the image
of $s-1$ forces $Nx=0$ by torsion freeness. Applying a cocharacter to
the identities and using $\zeta^n=1$ gives the two equivariance laws.

The lifting step in `lift_kernel` uses that $\operatorname{im} N$ is free
as a submodule of a finite free abelian group. Split the surjection onto
that image and subtract the resulting projection from the identity. This
retracts $X$ onto $\ker N$. Thus a linear map on $X$ taking $\ker N$ into
the image of an auxiliary map $f\colon\mathbb Z\to B$ can first be
restricted along the retraction, then lifted to $\mathbb Z$ by projectivity
of $X$. The two applications take $f$ to be multiplication by $n$ and
exponentiation with base $\zeta$, respectively.

For the kernel, suppose $yN=0$ and $\zeta^{y(Wx)}=1$ on $\ker N$.
Primitivity and the lifting step give $d$ with $nd=yW$ on $\ker N$.
Evaluating at $(s-1)x$ gives $nd(s-1)x=-ny(x)$, so $y=(-d)(s-1)$.
Conversely the two operator identities immediately give the vanishing
conditions for such differences.

For surjectivity, take an equivariant pair $(v,a)$. On $\ker N$ we have
$nv(x)=v(Nx)=0$. Thus $a$ is constant along each such orbit and
$a(x)^n=a(Nx)=1$. The primitive root generates these roots of unity,
so lift the exponents to an integral functional $d$ on $X$ with
$\zeta^{d(x)}=a(x)$ on $\ker N$. Applying this to $(s-1)x$ shows
$\zeta^{d((s-1)x)}=\zeta^{v(x)}$ for every $x$. The integer lifting step
with the zero operator gives $ny=v-d(s-1)$. Evaluate on $Nx$ and cancel
$n$ to obtain $yN=v$. For $Nx=0$, one has $v(Wx)=0$, and evaluating on
$Wx$ yields $ny(Wx)=nd(x)$, as required.
