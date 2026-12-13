# The real root after a Cayley transform

`exists_cayley_split_root` derives the needed character and root directly from the root plane relations. Write the new Cartan as the sum of the kernel of $\alpha$ and the line through $V$. Put $X=T-U$. Then $[T,X]=V$ and $[T,V]=U\ne0$, so $X\ne0$. Since $[V,T]=-U$ and $[V,U]=-T$, we have $[V,X]=X$. Elements of the kernel commute with $T$ by abelianness of the original Cartan and with $U$ by the root plane relations.

Choose a real linear functional $l$ with $l(X)=1$. The map $Y\mapsto l([Y,X])$, viewed as complex valued, reads off $b$ at $Y=Z+bV$ for $Z$ in the kernel. Its value at $V$ is one. The complexification of $X$ is a nonzero root vector for this real root. An element common to both Cartan subgroups fixes $T$ and $V$, so it fixes $U=[T,V]$ and $X$. Its character on the new root line is therefore one.
