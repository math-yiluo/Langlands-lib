# Lifting the exponential through the inverse differential: the proof

`diagramIsogenyExp` proves `DiagramIsogenyExpStatement` from
[DiagramIsogenyExp](DiagramIsogenyExp.md). It follows the argument sketched
on the statement page, after Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.1 and §5.3. The work is done by
`diagramIsogenyExp_of`, which derives the statement from two other
statements, `DiagramGeometricExpStatement` (the geometric exponential graph,
[DiagramGeometricExp](DiagramGeometricExp.md)) and
`DiagramToralExpStatement` (its restriction to a maximal torus,
[DiagramToralExp](DiagramToralExp.md)). The final theorem applies it to
`diagramGeometricExp` from `DiagramGeometricExpProof` and to
`diagramToralExp` from `DiagramToralExpProof`.

Throughout, $F$ is a characteristic zero nonarchimedean local field and $K$
is its separable closure. The maps are $j:R\to G$ and $i:T\to G$, maximal
tori of the connected reductive group $G$, and $q:W\to T$, $r:T\to W$ with
$r\mathbin{;}q=[n]_T$. Here $n>0$ is prime to the residue characteristic $p$.

## Geometric conjugacy of the tori

`exists_conjugatesTori` proves the first conjunct. Since $F$ has
characteristic zero, $K$ is an algebraic closure of $F$. By
`baseChange_of_algebraicExtension` the base change $G_K$ is connected
reductive, and by `maximalTorusBaseChangeForward` $j_K$ and $i_K$ are
maximal tori of $G_K$. `maximalTorusConjugacy` gives $g\in G_K(K)$ and an
isomorphism $c:R_K\cong T_K$ such that conjugation by $g$ carries $j_K$ to
$i_K\circ c$. This $g$ is
transported to a geometric point $h$ of $G$ through
`AffineWeil.sectionsCoeffEquiv` and `Lie.affineBaseChangeEquiv`. The section
of $h$ is $g$ again, so `GeometricLie.ConjugatesTori K j i h c` holds.

## Elementary lemmas

- `norm_natCast_eq_one`: with the normed structure
  `LocalGalois.localNormedField F`, $\|n\|=1$. The bound $\|n\|\le 1$ holds
  for every natural number in an ultrametric field. By
  `LocalExp.norm_nat_lt_one`, $\|n\|<1$ would force $p\mid n$.
- `isTopNilpotent_inv_smul`: if $X$ is topologically nilpotent then so is
  $n^{-1}X$. In each matrix representation $\rho$,
  $d\rho(n^{-1}X)^m=n^{-m}\,d\rho(X)^m$. Every entry is multiplied by a
  scalar of norm one, so the entries still tend to zero.
- `twistRationalMap_map` and `extend_targetMapLinear`: passing from rational
  points or rational Lie vectors to their images over $K$ commutes with a
  morphism of group schemes and with its differential.
- `targetMapLinear_comp_apply` and `targetMapLinear_nsmul`: the differential
  of a composite is the composite of the differentials. The differential of
  $[n]_T$ is multiplication by $n$ (from
  `Ngo.Hitchin.NormLifting.comp_nsmul_id`).
- `exists_toralVector`: if $h$ conjugates $j$ to $i$ through $c$, then for
  each rational $Y\in\operatorname{Lie}R$ there is
  $X\in\operatorname{Lie}T(K)$ with $\operatorname{Ad}(h)\,dj(Y)=di(X)$.
  Namely $X=dc(Y)$, by the tangent part of `GeometricLie.ConjugatesTori`.
- `smul_extend_inv`: if $\operatorname{Ad}(h)\,dj(Y)=di(X)$, then
  $\operatorname{Ad}(h)\,dj(n^{-1}Y)=di(n^{-1}X)$. Both sides are linear.
- `isogeny_lift`: for $X\in\operatorname{Lie}T(K)$ and $Z=dr(n^{-1}X)$,
  $$
    dq(Z)=X,\qquad nZ=dr(X).
  $$
  The first identity is $dq\circ dr=d[n]_T=n$; the second is linearity of
  $dr$.

## Transport of a rational pair to the torus

`toral_transport` is the step used twice. Assume
`DiagramGeometricExpStatement`, `DiagramToralExpStatement` and the
Waldspurger bound for $R$. Let $Y$ be a topologically nilpotent rational
Lie vector of $R$ with exponential $u$, and suppose
$\operatorname{Ad}(h)\,dj(Y)=di(X)$. Then there is $t\in T(K)$ with
$i(t)=h\,j(u)\,h^{-1}$, `DiagramExpPair T X t`, and a function $f$ with
$f(0)=1$ and $\chi(t)=f(d\chi(X))$ for every character $\chi$ of $T_K$.

The proof proceeds in four steps.

1. The rational part of `DiagramGeometricExpStatement` for $R$ (which uses
   the bound) makes $(Y,u)$, extended to $K$, a geometric exponential pair
   on $R$.
2. Functoriality along $j$ gives the pair $(dj(Y),j(u))$ on $G$, after
   rewriting with the two compatibility lemmas above.
3. Let $E$ be a `DiagramExponential G`. Its fields `graph`, `stable` and
   `conjugate` show that $(\operatorname{Ad}(h)\,dj(Y),\,h\,j(u)\,h^{-1})$
   is again a pair, that is, a pair $(di(X),\,h\,j(u)\,h^{-1})$.
4. `DiagramToralExpStatement` applied to $i$ yields $t$, the pair on $T$
   and the scalar function $f$.

## The main argument

`diagramIsogenyExp_of` proves the second conjunct. Let $u\in R(F)$ be
topologically unipotent.

1. `localExponential` (with the bound for $R$) gives a topologically
   nilpotent $Y$ with exponential $u$. `exponentialNaturality` shows that
   $dj(Y)$ is a topologically nilpotent logarithm of $j(u)$ in $G$.
2. Fix $h$ and $c$ with `GeometricLie.ConjugatesTori K j i h c`.
   `exists_toralVector` gives $X$ with $\operatorname{Ad}(h)\,dj(Y)=di(X)$.
   Then `toral_transport` gives $t$, the pair $(X,t)$ on $T$ and the scalar
   function $f$. These are the first required data.
3. By `isTopNilpotent_inv_smul`, $n^{-1}Y$ is topologically nilpotent.
   `localExponential` then gives its rational exponential $u'$. By
   `smul_extend_inv`, $\operatorname{Ad}(h)\,dj(n^{-1}Y)=di(n^{-1}X)$, so
   `toral_transport` gives $t'$ with `DiagramExpPair T (n⁻¹ • X) t'`.
4. Functoriality of the geometric graph along $r$ makes
   $(Z,a)=(dr(n^{-1}X),\,r(t'))$ a pair on $W$. By `isogeny_lift`,
   $dq(Z)=X$ and $nZ=dr(X)$.
5. Functoriality along $q$ makes $(dq(Z),q(a))=(X,q(a))$ a pair on $T$.
   Let $E$ be a `DiagramExponential T`. By its field `graph`, both $q(a)$
   and $t$ equal the value of $E$ at $X$, so $q(a)=t$.

These are the required data $(Z,a)$. The proof needs no exponential bound
for $G$, $T$ or $W$. It uses only the bound for $R$, through
`localExponential` and the rational part of
`DiagramGeometricExpStatement`.

The main proof raises `maxHeartbeats` to $10^6$: elaborating the whole
proof in one declaration exceeds the default limit.
