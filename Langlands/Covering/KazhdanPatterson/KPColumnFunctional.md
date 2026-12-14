# Fourier functionals from column differences

Use the setting of `KPColumnDifferenceSupport`, with a smooth representation $\rho$ of a covered mirabolic group, a smooth dual vector $\ell$ and the lifted column $u(c)$ for $c\in F^{m+1}$. Fix an additive Haar measure $\mu$ on the column space and a nontrivial continuous complex additive character $\chi$.

`Langlands.KazhdanPatterson.MirabolicRank.KPColumnFunctionalStatement` asserts that a unique linear functional $L$ satisfies $L(\rho(u(a))v)=\chi(a)L(v)$ for all $a,v$ and

$$
\int \chi(-c)\ell\big(\rho(u(c))(\rho(u(d))v-v)\big)\,d\mu(c)
 = (\chi(d)-1)L(v)
$$

for every $d,v$. The functional can be zero.

## Proof

Write $D_d=\rho(u(d))-1$ and denote the left side by $J_d(v)$. The support result `kpColumnDifferenceSupport` makes the integrand compactly supported and continuous. Integration therefore defines the linear form `columnDifferenceForm`. Translation invariance gives $J_d(\rho(u(a))v)=\chi(a)J_d(v)$, using commutativity of the columns.

In `kpColumnFunctional`, choose $a$ with $\chi(a)\ne1$ and set $L=J_a/(\chi(a)-1)$. Applying the transformation formula to differences and using $D_aD_d=D_dD_a$ gives

$$
(\chi(a)-1)J_d(v)=J_d(D_a v)=J_a(D_d v)=(\chi(d)-1)J_a(v).
$$

This proves the formula for every $d$. Its specialization to $a$ forces uniqueness. Only coefficients of differences need to be integrable.
