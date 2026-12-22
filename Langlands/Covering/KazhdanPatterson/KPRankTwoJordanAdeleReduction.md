# Small representatives of additive adèle classes

Let $F$ be a number field and $U$ a neighborhood of zero in its adèle ring. The lemma `eventually_small_adele_representatives` gives, for every idèle $t$ of sufficiently small norm and every adèle $x$, an element $q\in F$ with $t(q+x)\in U$. The threshold is uniform in $x$ and in the norm-one part of $t$. This uniformity allows comparison of translated lattice sums at the boundary of a Jordan integral.

The map `jordanContraction` extends the idèle norm section continuously to zero in the adèle ring. For $r\geq 0$ it multiplies each infinite component by $r^{1/[F:\mathbf Q]}$ and leaves finite components unchanged. At $r=0$ the infinite components vanish. Thus for any fixed idèle $u$ and adèle $y$, density of $F$ in the finite adèles puts $\mathrm{jordanContraction}(0)u(q+y)$ in the interior of $U$ for some $q\in F$. Continuity and compactness give a single neighborhood of $r=0$ valid for all pairs $(u,y)$ in a given compact product, allowing $q$ to vary.

Write $s$ for the norm section at $|t|$. Compactness of the norm-one idèle class group gives $a\in F^\times$ with $u=a s^{-1}t$ in a fixed compact set. Additive reduction gives $f\in F$ with $y=f+a^{-1}x$ in a second fixed compact set. The preceding argument applies since $su(q+y)=t(a(q+f)+x)$.
