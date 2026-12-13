# Semisimplicity for an intertwiner with scalar kernel

For vector spaces over a field $k$, `HasScalarKernel T U p a` says that $p:V\to W$ satisfies $Up=pT$ and $T$ acts by $a$ on $\ker p$. This describes the action on the middle space of a filtration when one piece is scalar. The application to rational Tate modules uses scalar extension to compare with complex weights.

The predicate persists under a field extension. Flatness preserves exactness at $V$ of the kernel inclusion followed by $p$. Extending the scalar identity on that inclusion therefore gives the desired identity on the new kernel.

Every eigenvalue of $T$ equals $a$ or is an eigenvalue of $U$. Indeed an eigenvector either lies in the kernel or maps to an eigenvector with the same eigenvalue. If $a$ is absent from the spectrum of $U$, the entire $a$-eigenspace of $T$ is the kernel.

Suppose further that $W$ is finite-dimensional and $U$ is semisimple. Its minimal polynomial $m$ is squarefree, and the absence of the eigenvalue $a$ means that $X-a$ does not divide $m$. The polynomial $(X-a)m$ is therefore squarefree. The identity $p m(T)=m(U)p=0$ puts the image of $m(T)$ inside the scalar kernel. Thus $(X-a)m$ annihilates $T$, proving semisimplicity without requiring surjectivity of $p$.
