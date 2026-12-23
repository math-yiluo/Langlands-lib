# The relative character on two torus covers

`Langlands.Endoscopy.Cover.RelativeCharacterStatement` gives the character
calculation on the torus in the proof of Kaletha, *Covers of reductive groups
and functoriality*, [arXiv:2209.14357v2](https://arxiv.org/abs/2209.14357v2),
§4.5, pp. 67–68, equation (4.5.1). It uses the torus construction of §2.2.
It works directly on the fibre product presenting the Baer difference, for
finite covers of any common degree $n>0$.

Let $S$ be the group of torus points. In the application to an auxiliary
datum it is $S_1(F)$, the centralizer on the auxiliary side. Let $R,X$ be
the finite pushouts of its pseudo-universal cover $U$ along two kernel
characters represented by $t_r,t_x$. Assume `WeilEvaluationStatement`, the
ordinary torus correspondence with bounded lifting and `TorusCoverAt` for
this torus. Denote the maps from $U$ to $R,X$ by $f,g$.

* `HasFiniteParameter` tests a continuous genuine character on the image of
  $U$ using `HasWeilValue`. Every parameter cochain $r$ of label $t_r$ gives
  a unique such character $\chi$ on $R$, and every $u_1$ of label $t_x$ gives
  a unique such $\mu$ on $X$.
* `HasRelativeParameter` tests a continuous character $I$ on $R\times_S X$
  at $(f(p),g(p))$ for every $p\in U$. Its restrictions to the two kernels
  must be the standard inclusion and the inverse inclusion, respectively.
  Every parameter cochain $k$ of label $t_r/t_x$ determines a unique $I$.
  This specification is independent of $r,u_1$.
* Given all three cochains, $z=k u_1/r$ is an ordinary continuous cocycle.
  For **every** $(a,b)\in R\times_S X$ over $s$, their characters satisfy
  $$\chi(a)L(z)(s)=I(a,b)\mu(b).$$

In (4.5.1) the parameters correspond respectively to $r_G/r_H$, $r_1^{-1}$
and the comparison of the canonical sections. Thus $L(z)$ plays the role
of $\Delta_{III_2}$. This result takes the cochains as inputs. It does not
identify the two finite pushouts with particular geometric covers or
construct the embeddings giving these cochains. No extension of $\mu$ to a
product of characters on the endoscopic and auxiliary groups is assumed.
