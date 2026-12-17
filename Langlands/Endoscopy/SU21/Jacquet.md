# Convergence on the normalized induced space

`Langlands.Endoscopy.SU21.JacquetStatement F E` states the convergence
and linear mapping assertions of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §2.7, printed p. 60 before Proposition 2.7.4.
The registered source is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Let $E/F$ be a quadratic extension of characteristic-zero nonarchimedean
local fields. The statement includes separability, finite dimensionality,
the module topology and Borel measurable spaces. Take unitary characters
$\chi,\mu$ of $E^\times,E^1$ and additive Haar measures on $E,E_0$.
Use [the normalized model and raw integrals](Induced.md).

* For $\Re s>-1/2$, every $f\in I(s,\chi,\mu)$, $g\in G$, and $b\in E$,
  the function $c\mapsto f(\widetilde w^{-1} n(b,c)g)$ is absolutely
  integrable on $E_0$.
* For $\Re s>0$ the same function of $(b,c)$ is absolutely integrable
  with respect to the product measure. On this half-plane the iterated
  intertwining integral gives a complex linear map from $I(s,\chi,\mu)$
  to $I(-s,{}^c\chi^{-1},\mu)$. For every nontrivial continuous unitary
  additive character $\psi_E$, the iterated integral with factor
  $\psi_E(-b)$ at $g=1$ gives a complex linear functional on the source.

Positive rescaling of the measures only rescales these maps. Thus this
assertion permits general Haar measures, including the self-dual ones.
The integrability conclusions make sense independently of the values of
total integrals at parameters beyond the convergence regions. This does
not specify the continuation of either map.
