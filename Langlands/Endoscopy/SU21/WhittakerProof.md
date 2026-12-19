# Proof of the Whittaker uniqueness statement for SU(2,1)

The module `Langlands.Endoscopy.SU21.WhittakerProof` proves
`Langlands.Endoscopy.SU21.WhittakerStatement` as the theorem
`Langlands.Endoscopy.SU21.whittakerStatement`. The statement and its source
(Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, §2.7) are
described in `Whittaker.md`. The proof below is a direct argument on the open
Bruhat cell and does not follow a proof in that source.

Write $I=I(s,\chi,\mu)$ for `induced s χ μ`, $n(b,c)$ for the unipotent element
with $b\in E$ and $c$ in the trace-zero line $E_0$, $w$ for the Weyl element,
$R_{n(b,c)}$ for `rightN b c`, and $f^\circ(b,c)=f(w^{-1}n(b,c))$ for the
open-cell restriction `cell f 1 b c`. Let $W$ be `whittaker ψE dx dy`. The proof
does not use the hypotheses that $\chi$ and $\mu$ are unitary.

## Group-theoretic input

* *Bruhat cells.* An element $g$ with $g_{20}\ne 0$ lies in $MNw^{-1}N$, with the
  right unipotent coordinates read off from its last row (`bigcell_decomp`). If
  $g_{20}=0$, the form identity $r_1\bar r_3+r_3\bar r_1=r_2\bar r_2$ for the last
  row (`row_identity`) gives $g_{21}=0$, and then $g$ lies in the Borel subgroup
  $MN$ (`upper_decomp`).
* *Translations.* From `n_mul`, $R_{n(d,e)}R_{n(b,c)}=R_{n(d+b,\,e+c+\mathrm{skew}(d,b))}$
  (`rightN_rightN`), two right translations commute up to the central
  translation $R_{n(0,\,\mathrm{skew}(b,d)-\mathrm{skew}(d,b))}$ (`rightN_swap`), and
  $(R_{n(d,e)}f)^\circ(b,c)=f^\circ(b+d,\,c+e+\mathrm{skew}(b,d))$ (`cell_rightN`).
  Functions in $I$ are left $N$-invariant, so $R_{n(b,c)}f(1)=f(1)$ (`rightN_one`).
* *Factorization.* With $a$ the pivot $x\bar x/2+y$ of $(x,y)$,
  $w^{-1}n(x,y)w^{-1}=m(\bar a^{-1})\,n(\cdot,-y)\,w^{-1}\,n(-x/a,\cdot)$ (`factorization`).
  This section restates as private lemmas the identities `central_coordinate`,
  `bar_pivot`, `upper_factor` and `factorization`, which are private in
  `Langlands.Endoscopy.SU21.BruhatProof`.

## Sections of the induced space

* *Test sections.* For Schwartz–Bruhat functions $\varphi$ on $E$ and $h$ on $E_0$,
  `sec s χ μ φ h` is zero off the open cell, and on it equals the inducing weight
  of $1/\bar g_{20}$ times $\varphi(g_{21}/g_{20})\,h(\text{trace-zero part of }g_{22}/g_{20})$.
  It satisfies the transformation law (`sec_law`), is locally constant
  (`sec_locallyConstant`), so lies in $I$ (`sec_mem`), has open-cell restriction
  $\varphi(b)h(c)$ (`sec_cell`) and vanishes at the identity (`sec_one`).
* *Determination by the open cell.* If $f\in I$ and $f^\circ=0$, then $f=0$
  (`eq_zero_of_cell`). On the open cell this is the transformation law. The value
  $f(1)$ vanishes by local constancy, because $wn(t,0)w\to 1$ as $t\to0$ and
  lies in the open cell for $t\ne0$. On the Borel subgroup it is the
  transformation law again.
* *Compact support.* If $k\in I$ and $k(1)=0$, then $k^\circ$ has compact support
  (`cell_hasCompactSupport`). By the factorization, $k^\circ(x,y)$ is a multiple
  of $k(wn(\xi,\eta)w)$ with $\xi=-x/a$ and $\eta$ the trace-zero part of
  $-y/(a\bar a)$, which equals $k(1)=0$ when $\xi,\eta$ are small (`exists_ell_eq`).
  The valuation estimates $|x|^2\le|a|$ and $|2y|\le|a|$ (`sq_le_pivot`,
  `two_mul_le_pivot`) then bound the support (`cell_bound`).

## The Whittaker integral

Translation invariance of the Haar measures gives
$W(R_{n(d,e)}f)=\psi_E(d)W(f)$ (`whittaker_rightN`). $W$ is additive and
homogeneous on integrable functions, and integrability is preserved by these
operations (`integrable_rightN`, `integrable_smul`, `integrable_add`).
Test sections are integrable with
$W(\mathrm{sec}(\varphi\otimes h))=\int\varphi(b)\psi_E(-b)\,db\cdot\int h$
(`sec_whittaker`).

## Decomposition into box translates

Let $k\in I$ with $k(1)=0$ and $G=k^\circ$. Since $G$ is locally constant with
compact support, it is invariant under translation by a neighbourhood of zero
(`invariant_near_zero`). Choose a compact open subgroup $V\subseteq E_0$ inside
that neighbourhood, and then a compact open subgroup $U\subseteq E$ such that
$U\times V$ leaves $G$ invariant, $\|\psi_E(u)-1\|<1/2$ on $U$, and
$\mathrm{skew}(u,\beta)\in V$ for $u\in U$ and $\beta$ in the projection of the
support of $G$. The last condition comes from a tube lemma (`eventually_skew_mem`).
Compact open subgroups inside a neighbourhood come from the valuation balls
(`exists_compact_subgroup`, `exists_compact_subgroup_traceZero`). Since $U$ is a
group, every power $\psi_E(u)^m$ stays within $1/2$ of $1$, so $\psi_E$ is
trivial on $U$ (`psi_eq_one`).

The box $B=\mathrm{sec}(\mathbf 1_U\otimes\mathbf 1_V)$ then has
$W(B)=\operatorname{vol}(U)\operatorname{vol}(V)\ne0$ (`box_whittaker`). For
$(\beta,\gamma)$ in the support of $G$ one has
$(R_{n(-\beta,-\gamma)}B)^\circ(b,c)=1$ if $b-\beta\in U$ and $c-\gamma\in V$, and
$0$ otherwise (`cell_box`). Cover the support of $G$ by finitely many cosets of
$U\times V$ with representatives in the support. Then
$k=\sum_q G(\beta_q,\gamma_q)\,R_{n(-\beta_q,-\gamma_q)}B$, by comparing open-cell
restrictions and applying `eq_zero_of_cell` (`mem_span`). The same $U$, $V$ serve
two such sections at once (`exists_box`).

By induction over the span of the translates of $B$ (`span_property`), every
element of it lies in $I$, is Whittaker integrable, and satisfies
$L(g)W(B)=W(g)L(B)$ for every Whittaker form $L$. Hence every $k\in I$ with
$k(1)=0$ is Whittaker integrable (`integrable_of_one`). For two such sections
$k,h_0$ and every Whittaker form $L$, $L(k)W(h_0)=W(k)L(h_0)$ (`form_compare`).

## The functional

Fix $u_0$ with $\psi_E(u_0)\ne1$; it exists because $\psi_E$ is nontrivial. Put
$\Omega=$ `regularWhittaker ψE dx dy u₀`, that is,
$\Omega(f)=W(D_{u_0}f)/(\psi_E(u_0)-1)$ with $D_uf=R_{n(u,0)}f-f$. For
$f\in I$, $D_uf\in I$ vanishes at the identity (`diff_mem`, `diff_one`), so the
previous section applies to it. For integrable $k$,
$W(D_uk)=(\psi_E(u)-1)W(k)$ (`whittaker_diff`).

* *Central differences.* For $h\in I$ and central $z$,
  $W(R_{n(0,z)}h-h)=0$ (`whittaker_central`). Indeed $D_{u_0}$ commutes with the
  central translation, so $(\psi_E(u_0)-1)\,W(R_{n(0,z)}h-h)$ equals
  $W(R_{n(0,z)}D_{u_0}h-D_{u_0}h)=(\psi_E(0)-1)W(D_{u_0}h)=0$.
* *Independence of the shift.* $D_{u_0}D_uf-D_uD_{u_0}f$ is a central difference
  by `rightN_swap`, so $(\psi_E(u_0)-1)W(D_uf)=(\psi_E(u)-1)W(D_{u_0}f)$ and
  $\Omega=$ `regularWhittaker ψE dx dy u` on $I$ whenever $\psi_E(u)\ne1$
  (`regular_eq`).
* *Whittaker form.* Additivity and homogeneity follow from those of $D_{u_0}$ and
  of $W$ on integrable functions. For equivariance,
  $D_{u_0}R_{n(b,c)}f$ is a central difference plus $R_{n(b,c)}D_{u_0}f$, so
  $\Omega(R_{n(b,c)}f)=\psi_E(b)\Omega(f)$ (`regular_form`).
* *Comparison with the integral.* If $f$ is Whittaker integrable,
  $\Omega(f)=W(f)$ by `whittaker_diff` (`regular_eq_whittaker`).
* *Nonvanishing.* For a box $B$ in $I$, $\Omega(B)=W(B)\ne0$.
* *Uniqueness.* For a Whittaker form $L$, $L(D_{u_0}f)=(\psi_E(u_0)-1)L(f)$.
  With $h_0=B$, `form_compare` gives $L(f)=\frac{L(B)}{W(B)}\,\Omega(f)$ for all
  $f\in I$ (`regular_unique`).
* *Compact support.* For $f\in I$ and any $u$, $D_uf$ vanishes at the identity,
  so its open-cell restriction has compact support by `cell_hasCompactSupport`.

`invariant_near_zero` follows the argument of `left_invariant_near_one` in
`Langlands.Representation.Hecke.CommonInvarianceProof`, for additive groups.
