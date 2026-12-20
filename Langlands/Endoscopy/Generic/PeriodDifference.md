# One left difference in the generic existence test

`Langlands.Endoscopy.Generic.PeriodDifferenceStatement` is a sufficient criterion for existence of a generic member, the part of the archimedean argument in AGIKMS D.1 (p. 180) for which Shelstad, *Tempered endoscopy for real groups III*, §11, internal p. 42, recalls the results of Kostant and Vogan. The estimate here is an independent application of Haar translation, dominated convergence and the uniform boundedness principle to [cutoff periods](PacketPeriod.md).

Fix the Whittaker datum $w=(U,\chi)$ with a left and right invariant Haar measure on $U$. Take a finite family $R_a$ of jointly continuous Hilbert representations of the Lie group. Assume each smooth-vector space with its topology of iterated Lie derivatives is barrelled over $\mathbb C$. Write

$$
 F_a(x,v)=L_a(R_a(x)v),\qquad
 A_a(c,v)=\int_U c(x)\chi(x)^{-1}F_a(x,v)\,dx
$$

for continuous linear functionals $L_a$ on the Hilbert spaces. Let $c_n$ be continuous compactly supported functions bounded by one in absolute value, tending pointwise to one. Choose $u\in U$ and $b\in\mathbb C$ with $b\ne\chi(u)$. Suppose

* $x\mapsto F_a(ux,v)-bF_a(x,v)$ is integrable for every $a$ and every smooth $v$.
* There are smooth $v_a$ such that $\sum_a A_a(c_n,v_a)$ does not tend to zero and, for each $a$,

$$
 \int_U |c_n(u^{-1}x)-c_n(x)|\,|F_a(x,v_a)|\,dx\longrightarrow 0.
$$

Then at least one of the smooth representations is generic for $w$. Taking $b=1$ gives the ordinary first difference when $\chi(u)\ne 1$. Taking $u=1$, $b=0$ covers absolutely integrable coefficients and makes the cutoff error zero. Establishing integrability, cutoff control and nonvanishing for a given family is additional work. This criterion alone implies neither uniqueness nor a packet label.
