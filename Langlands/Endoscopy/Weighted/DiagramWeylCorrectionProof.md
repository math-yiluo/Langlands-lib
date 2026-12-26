# Matching the two Frobenius corrections on reference tori

`Langlands.Endoscopy.Weighted.diagramWeylCorrection` proves
`Langlands.Endoscopy.Weighted.DiagramWeylCorrectionStatement` by applying
`diagramWeylCorrection_of_lang` to `diagramWeylLang` from
`Langlands.Endoscopy.Weighted.DiagramWeylLangProof`. The reduction uses
`DiagramWeylLangStatement` to match the corrections modulo the reference torus.

The statement and its conventions are on the page of
`Langlands.Endoscopy.Weighted.DiagramWeylCorrection`. Write $\bar F$ for the
separable closure of $F$, $\sigma$ for `diagramFrobenius F`, $J\subset C(\bar F)$
for the image of $r:R\to C$ on $\bar F$-points, $f=v$, $i=t$ and $j=u$ on
$\bar F$-points, and $y=\sigma(h)h^{-1}$. The statement page gives the source
context in Waldspurger's work. The difference of the two Weyl actions comes from
an element $m$ of the normalizer of $J$. The Lang statement realizes the action of
$m$ on $J$ by an unramified integral coboundary $a\sigma(a)^{-1}$. The two
elements differ by an element of the centralizer of $J$, which is $J$ itself.

## Group-theoretic lemmas

The section `Algebra` of the namespace
`Langlands.Endoscopy.Weighted.DiagramWeylCorrectionProof` contains elementary facts
about abstract groups.

- `map_conj_mul_eq` and `map_conj_inv_eq` show that if $a$ and $b$ normalize a
  subgroup $K$, then $ab$ and $a^{-1}$ also normalize $K$. Both follow
  from `Subgroup.map_map` and the identities
  $\operatorname{Int}(ab)=\operatorname{Int}(a)\circ\operatorname{Int}(b)$ and
  $\operatorname{Int}(a^{-1})\circ\operatorname{Int}(a)=\mathrm{id}$.
- `commute_inv_mul_of_conj_eq` deduces that $p^{-1}m$ commutes with $b$ from
  $pbp^{-1}=mbm^{-1}$.
- In `conj_apply_eq_symm`, let $i:T\to G$ be a homomorphism from a commutative group,
  and let $N_1,N_2\in G$ and $w_1,w_2\in\operatorname{Aut}(T)$ satisfy
  $i(w_k x)=N_k\,i(x)\,N_k^{-1}$. If $N_2^{-1}N_1=n\,i(z)$, then
  $n\,i(x)\,n^{-1}=i(w_2^{-1}w_1x)$ for all $x$. Indeed
  $n=N_2^{-1}N_1 i(z)^{-1}$, conjugation by $i(z)$ is trivial on the image of $i$
  because $T$ is commutative, and conjugation by $N_2^{-1}$ sends $i(w_1x)$ to
  $i(w_2^{-1}w_1x)$.
- `range_map_conj_eq` shows that conjugation by $n$ maps the image of $i$ onto
  itself if $n\,i(x)\,n^{-1}=i(e x)$ for all $x$ and some automorphism $e$ of $T$.

## Points of tori

The section `Points` contains three facts about points of group schemes.

`affinePointsTarget_smul` says that for a homomorphism $f:G\to H$ of group schemes
over a field $k$ and an automorphism $\tau$ of a $k$-algebra $K$, the map $f$ on
$K$-points commutes with the action of $\tau$. Both sides are composites of
morphisms of schemes over $\operatorname{Spec}k$, so the equality is associativity
of composition after unfolding `GaloisPoint.conjugate` and
`affinePointsTarget_apply`.

In `mem_range_of_commute_rationalPoints`, over an algebraically closed field $k$, let
$r:R\to C$ be a maximal torus of a connected reductive group. A rational point $c$
of $C$ that commutes with every rational point of $R$ lies in the image of $R$.
The proof shows that $r$ followed by inner conjugation by $c$ (`C.innerIso c`)
equals $r$. The two morphisms agree on the rational points of $R$ by the
commutation hypothesis and `comp_innerIso_hom`. The torus $R$ is smooth over the
field, hence reduced
(`Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field`),
and $C$ is affine, hence separated, over $k$. So `hom_ext_rationalPoints` shows
that the two morphisms of schemes coincide, and `hom_ext_points` upgrades this to
an equality of group-scheme maps. By `mem_torusCentralizer_base_iff`, $c$ is then a
point of the centralizer functor `torusCentralizer r`. This functor equals the
image of $r$ by `maximalTorusCentralizer`.

`mem_range_of_commute` extends this to $K$-points for an algebraically closed
extension $K$ of an arbitrary field $k$. By
`connectedReductiveFieldExtensionStatement` the base change of $C$ to $K$ is
connected reductive, and by `maximalTorusBaseChange` the base change of $r$ is a
maximal torus. The isomorphisms
`GaloisPointComparison.baseChangeCoeffEquiv` identify rational points of the base
changes with $K$-points of $C$ and $R$. Under these identifications the map
induced by the base change of $r$ is $r$ on $K$-points
(`GaloisPointComparison.baseChangeCoeffEquiv_map`), so the hypothesis and the
conclusion transfer to the previous lemma.

## The reduction

Let the data of `DiagramWeylCorrectionStatement` be given, with
`DiagramWeylComparison` for $q$ and an $h$ such that $y=\sigma(h)h^{-1}$ normalizes
the image of $j$. Since $F$ is perfect, $\bar F$ is algebraically closed
(`IsSepClosed.isAlgClosed_of_perfectField`).

1. The field `frobenius` of `DiagramWeylComparison` gives $w_1$ and $n_1\in C(\bar F)$
   normalizing $J$ with $i(w_1x)=\operatorname{Int}(f n_1)(i x)$ and
   $\sigma q(x)=q(w_1(\sigma x))$. The field `lift`, applied to $y$, gives $w_2$ and
   $n_2$ normalizing $J$ with $i(w_2x)=\operatorname{Int}(f n_2)(i x)$ and
   $\operatorname{Int}(y)\,j(q(x))=j(q(w_2x))$.
2. The element $m=n_2^{-1}n_1$ normalizes $J$ (`map_conj_inv_eq`,
   `map_conj_mul_eq`). The hypothesis `DiagramWeylLangStatement`, applied to $C$,
   $L$, $r$ and $P$, gives $a\in$ `unramifiedUnit L` such that $a\sigma(a)^{-1}$ and
   $m$ act in the same way on $J$ by conjugation.
3. By `commute_inv_mul_of_conj_eq`, $d=(a\sigma(a)^{-1})^{-1}m$ commutes with every
   element of $J$. By `mem_range_of_commute`, $d\in J$. The field `torus` gives
   $f(d)=i(z)$ for some $z\in T(\bar F)$.
4. Put $g=f(a)$ and $n=g\sigma(g)^{-1}$. Since $f$ commutes with $\sigma$
   (`affinePointsTarget_smul`), $f(a\sigma(a)^{-1})=n$, so
   $(f n_2)^{-1}f(n_1)=f(m)=n\,i(z)$.
5. `conj_apply_eq_symm` gives $\operatorname{Int}(n)(i x)=i(w_2^{-1}w_1x)$ for all
   $x$. Then `range_map_conj_eq` shows that $n$ normalizes the image of $i$.
6. For the last clause, let $i(y')=\operatorname{Int}(n)(i(\sigma x))$. By step 5,
   $i(y')=i(w_2^{-1}w_1\sigma x)$. The map $t$ is a closed immersion, hence a
   monomorphism (`mono_overHom`), so $i$ is injective (`cancel_mono`) and
   $y'=w_2^{-1}w_1\sigma x$. Therefore
   $\operatorname{Int}(y)\,j(q(y'))=j(q(w_1\sigma x))=j(\sigma q(x))=\sigma\,j(q(x))$,
   using step 1 and `affinePointsTarget_smul` for $u$.
