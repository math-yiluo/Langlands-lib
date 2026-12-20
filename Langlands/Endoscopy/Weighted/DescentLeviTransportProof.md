# Proof of the transport of a stable Lie class into the Levi

`Langlands.Endoscopy.Weighted.descentLeviTransport` proves
`Langlands.Endoscopy.Weighted.DescentLeviTransportStatement` (W4 §5.4,
p. 152): for a closed subgroup $f:H\to M$ whose geometric points are
$yNy^{-1}$, the map $\Phi=$ `leviLieTransport K f` carries the rational
points $V$ of a geometric class of $\mathrm{Lie}(H)$ bijectively onto the
rational class `transportedClass Γ {Z | ∃ n ∈ N, n • Z₀ = Z} y`, and
representatives of the $H(F)$-classes in $V$ to representatives of the classes
of `rationalConjugate j N y`. Notation is that of the statement page.

## Compatibilities

The namespace `DescentLeviTransportProof` collects the compatibilities used:

- `transport_eq`: $\Phi(Y)=df_K(Y_K)$, where $Y_K$ is the image of $Y$ in
  $\mathrm{Lie}(H)(K)$ (`lieKernelTargetLinear_map`).
- `target_galois`: $df_K$ commutes with the coefficient action of $\Gamma$
  (the same lemma with a Galois automorphism as coefficient map).
- `target_adjoint`: $df_K(\mathrm{Ad}(h)W)=\mathrm{Ad}(f(h))\,df_K(W)$ for
  $h\in H(K)$ (`lieKernelHomLinear_adjoint`).
- `target_conjugate`, `target_extend`: the map $H(K)\to M(K)$ commutes with
  the Galois action on points and with the extension of rational points
  (`affinePointsTarget_naturality`).
- `transport_adjoint`: $\Phi(\mathrm{Ad}(r)Y)=j(f(r))\cdot\Phi(Y)$ for
  $r\in H(F)$, from `lieKernelHomLinear_adjoint` over $F$ and
  `adjoint_naturality` for $F\to K$. This is conclusion 2.

## Main proof

Since $f$ is a closed subgroup, `IsClosedSubgroup.mono_overHom` makes it a
monomorphism, so $df_F$, $df_K$ (`Lie.targetMapLinear_injective`) and
$H(K)\to M(K)$ (cancellation of the monomorphism) are injective. Hence $\Phi$
is injective, using `Lie.lieKernelMapLinear_base_injective`, and its values
are Galois-fixed by `Lie.lieKernelMapLinear_base_fixed`. Hypothesis 2 turns
membership in $yNy^{-1}$ into membership in the image of $H(K)$.

By hypotheses 4 and 5, fix $w_0\in W$ and $n_0\in N$ with
$n_0\cdot Z_0=y^{-1}\cdot df_K(w_0)$. Write $Y_K=\iota(Y)$; then
$\Phi(Y)=df_K(Y_K)$ (`lieKernelTargetLinear_map`).

- *Maps to.* For $Y\in V$, hypothesis 3 gives $w\in W$ and $g\in H(K)$ with
  $\mathrm{Ad}(g)Y_K=w$, so $\Phi(Y)=f(g^{-1})\cdot df_K(w)$. Hypothesis 5
  gives $n_1\in N$ with $n_1\cdot Z_0=y^{-1}\cdot df_K(w)$; writing
  $f(g^{-1})=ymy^{-1}$ with $m\in N$ gives
  $y^{-1}\cdot\Phi(Y)=(mn_1)\cdot Z_0$.
- *Onto.* Let $Z$ be Galois-fixed with $y^{-1}\cdot Z=n\cdot Z_0$, $n\in N$.
  The element $y(nn_0^{-1})y^{-1}$ of $yNy^{-1}$ is $f(h)$ for some
  $h\in H(K)$; then $X=\mathrm{Ad}(h)w_0$ satisfies $df_K(X)=Z$. As
  $df_K$ is injective and Galois-equivariant, $X$ is Galois-fixed, so
  `Lie.exists_lieKernelMapLinear_eq_of_fixed` gives a rational $Y$ with
  $Y_K=X$. Then $\mathrm{Ad}(h^{-1})Y_K=w_0$, so $Y\in V$ by hypothesis 3,
  and $\Phi(Y)=Z$.
- *Rational conjugates.* If $j(m)\in yNy^{-1}$ for $m\in M(F)$, then
  $j(m)=f(g)$ for some $g\in H(K)$; $g$ is Galois-fixed because
  $f(\sigma g)=\sigma f(g)=j(m)$ and $H(K)\to M(K)$ is injective, so
  `GaloisPoint.mem_range_extend_iff_algebraic` gives $g=j_H(r)$ with
  $r\in H(F)$, and $j(f(r))=f(j_H(r))=j(m)$. Conversely
  $j(f(r))=f(j_H(r))$ lies in the image of $H(K)$. This is conclusion 3.
- *Representatives.* $\Phi(S)\subseteq C$ because $S\subseteq V$. Every
  $Z\in C$ is $\Phi(Y)$ with $Y\in V$, and $Y=\mathrm{Ad}(r)Y'$ with
  $Y'\in S$, so $Z=j(f(r))\cdot\Phi(Y')$. If $n\cdot\Phi(Y)=\Phi(Y')$ with
  $Y,Y'\in S$ and $n$ in `rationalConjugate j N y`, then $n=j(f(r))$, so
  $\Phi(\mathrm{Ad}(r)Y)=\Phi(Y')$, $\mathrm{Ad}(r)Y=Y'$ by injectivity, and
  $Y=Y'$ by hypothesis 6.

The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
