# Harish-Chandra's isomorphism for a regular twist

The theorem `harishChandraMap_isomorphism` proves
`HarishChandraMapStatement`. This is Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, IX.1.5, printed pp. 988–989.
Let $\mathfrak g$ be a finite-dimensional complex Lie algebra, $\mathfrak h$
a split Cartan subalgebra, $\mathfrak q$ the sum of the nonzero weight spaces,
and $\sigma$ a regular twist. Then $\sigma$ preserves $\mathfrak q$,
$D_\star(\sigma)=\det(1-\sigma\mid\mathfrak q)\ne0$, and
\[
\Gamma_\sigma:\mathrm{Sym}(\mathfrak q)\otimes\mathrm{Sym}(\mathfrak h)\to
U(\mathfrak g),\qquad
X^{\otimes d}\otimes H\mapsto (R_{\sigma X}-L_X)^d\,H,
\]
is a linear bijection. Here $\mathrm{Sym}(\mathfrak q)$ is
`symmetricTensors`, the span of the tensor powers in
$\mathrm{Tens}(\mathfrak q)$, and $H\in\mathrm{Sym}(\mathfrak h)$ acts through
`cartanEnveloping`.

The first two assertions are `IsRegularTwist.mapsTo_rootSubmodule` and
`IsRegularTwist.starDiscriminant_ne_zero` from
`Langlands.Stabilization.Local.Archimedean.HarishChandraMapRoots`. The
bijectivity is `symmetricHarishChandraMap_bijective_of_isCompl`. It is applied
with the complement $\mathfrak g=\mathfrak q\oplus\mathfrak h$
(`rootSubmodule_isCompl`) and with the automorphism $\tau=\sigma-1$ of
$\mathfrak q$, which is injective by `IsRegularTwist.sub_injective` and hence
bijective in finite dimension.

The proof is a leading-term (symbol) argument in the PBW filtration
$U_0\subseteq U_1\subseteq\cdots$ of $U(\mathfrak g)$. It is the standard
argument for Harish-Chandra's lemma, but organized around an explicit
identification of the source with a polynomial ring.

## Symbols

Fix a basis $(b_c)_{c\in I}$ of $\mathfrak g$ and an ordering of $I$. The
Library module `Langlands.Algebra.LieEnvelopingSymbol` provides the
degree-$n$ symbol $\mathrm{symbol}_n:U(\mathfrak g)\to\mathbb C[X_c:c\in I]$.
It is the degree-$n$ homogeneous part of the PBW coordinates, and $\xi(y)$
denotes the linear form $\sum_c y_c X_c$ of $y\in\mathfrak g$. The facts used
are these:

- $\mathrm{symbol}_n$ vanishes on $U_m$ for $m<n$;
- it is multiplicative from $U_a\times U_c$ to degree $a+c$, with
  $\mathrm{symbol}_1(y)=\xi(y)$;
- an element of $U_{n+1}$ with zero degree-$(n+1)$ symbol lies in $U_n$;
- an element of $U_0$ with zero degree-$0$ symbol is zero.

## Steps

1. Generators (section `Symbol`). For $X\in\mathfrak q$, $d\ge0$ and
   $h_1,\dots,h_e\in\mathfrak h$, put
   $Y=\texttt{cartanEnveloping}(h_1\cdots h_e)$. This is the symmetrization of
   $h_1\cdots h_e$. By `symmetricAlgebraSymmetrize_prod_mem` it lies in $U_e$.
   By `symmetricAlgebraSymmetrize_prod_sub_word_mem` it differs from the
   ordered product $h_1\cdots h_e$ by an element of $U_{e-1}$, so its
   degree-$e$ symbol is $\xi(h_1)\cdots\xi(h_e)$
   (`symbol_cartanEnveloping_prod`). Induction on $d$, using
   $(R_{\sigma X}-L_X)Z=Z\,\sigma X-XZ$, shows
   (`twistedCommutator_pow_symbol`) that $(R_{\sigma X}-L_X)^dY\in U_{d+e}$,
   with degree-$(d+e)$ symbol
   $(\xi(\sigma X)-\xi(X))^d\,\xi(h_1)\cdots\xi(h_e)$.
   `symmetricHarishChandraMap_tmul` identifies $\Gamma_\sigma$ on
   $X^{\otimes d}\otimes h_1\cdots h_e$ with this element.

2. Polynomial spans (section `Polynomial`). Let $f:V\to\mathbb C[X_c]$ and
   $g:W\to\mathbb C[X_c]$ be linear, and let `powerProductSpan f g n` be the
   span of the products $f(x)^d\,g(w_1)\cdots g(w_e)$ with $d+e\le n$.
   Products of such spans add their indices
   (`mul_mem_powerProductSpan`). The reason is that
   $f(x)^df(y)^{d'}$ is a product of $d+d'$ values of $f$, so polarization
   (`Langlands.Algebra.Polarization.prod_mem_span_pow`) places it in the span
   of the powers $f(z)^{d+d'}$. If every variable lies in the index-$1$ span,
   then every monomial $X^\alpha$ lies in the span of index $|\alpha|$. Hence
   every polynomial of total degree at most $n$ lies in the index-$n$ span
   (`mem_powerProductSpan_of_totalDegree_le`). If the values of $f$ and $g$
   are homogeneous of degree $1$, each generator is homogeneous of degree
   $d+e$ (`isHomogeneous_gen`). A nonzero polynomial has a nonzero top
   homogeneous component (`homogeneousComponent_totalDegree_ne_zero`).

3. Abstract criterion (`bijective_of_symbol`). Let
   $\Phi:\mathbb C[X_c]\to U(\mathfrak g)$ be linear. Suppose it sends each
   generator $f(x)^d g(w_1)\cdots g(w_e)$ into $U_{d+e}$, with
   degree-$(d+e)$ symbol equal to that generator, and suppose all variables
   lie in the index-$1$ span. Span induction gives the following for every
   $p$ in the index-$n$ span: $\Phi(p)\in U_n$, and
   $\mathrm{symbol}_n(\Phi p)$ is the degree-$n$ homogeneous component of
   $p$. Injectivity follows by taking $n$ to be the total degree of a nonzero
   $p$ in the kernel, since the top component of $p$ is nonzero. Surjectivity
   follows by induction on the filtration degree. For $P\in U_n$, the
   polynomial $\mathrm{symbol}_n(P)$ is homogeneous of degree $n$, so it lies
   in the index-$n$ span, and $P-\Phi(\mathrm{symbol}_nP)$ has zero
   degree-$n$ symbol. This difference is $0$ when $n=0$ and lies in
   $U_{n-1}$ otherwise.

4. Identification of the source (`symmetricHarishChandraMap_bijective_of_isCompl`).
   Take bases $(e_i)$ of $\mathfrak q$ and $(h_j)$ of $\mathfrak h$, and let
   $b$ be the basis of $\mathfrak g=\mathfrak q\oplus\mathfrak h$ formed by
   them, indexed by $I=I_{\mathfrak q}\sqcup I_{\mathfrak h}$. Let
   $\tau:\mathfrak q\to\mathfrak q$ be a linear automorphism with
   $\tau x=\sigma x-x$. The linear map
   \[
   \Theta:\mathrm{Sym}(\mathfrak q)\otimes\mathrm{Sym}(\mathfrak h)\to
   \mathbb C[X_c:c\in I]
   \]
   is the composite of three maps. First comes the projection
   $\mathrm{Sym}(\mathfrak q)\to S(\mathfrak q)$ to the symmetric algebra.
   Then comes the polynomial coordinate isomorphism
   `SymmetricAlgebra.equivMvPolynomial` on each factor; on the
   $\mathfrak q$ factor it is taken for the basis
   $(\tau^{-1}e_i)$. Last comes Mathlib's `MvPolynomial.tensorEquivSum`. The
   projection is injective on the symmetric tensors
   (`Langlands.Algebra.SymmetricTensorSymmetrization.algHom_injOn`). Over a
   field, tensor products of injective maps are injective, so $\Theta$ is
   injective. Put $f(x)=\xi(\tau x)$ for $x\in\mathfrak q$ and
   $g(h)=\xi(h)$ for $h\in\mathfrak h$. Checking on basis vectors shows that
   $\Theta(x^{\otimes d}\otimes h_1\cdots h_e)=f(x)^d\,g(h_1)\cdots g(h_e)$.
   Moreover $X_{(i)}=f(\tau^{-1}e_i)$ and $X_{(j)}=g(h_j)$, so step 2 shows
   that $\Theta$ is surjective, hence a linear isomorphism. Since
   $f(x)=\xi(\sigma x)-\xi(x)$, step 1 shows that
   $\Phi=\Gamma_\sigma\circ\Theta^{-1}$ satisfies the hypotheses of step 3,
   with the values of $\xi$ homogeneous of degree $1$ (`ξ_isHomogeneous`).
   So $\Phi$ is bijective, and so is $\Gamma_\sigma=\Phi\circ\Theta$.

## Relation to the source

Mœglin–Waldspurger state the isomorphism after IX.1.5 (1) and attribute it to
Harish-Chandra. The Lean proof does not follow a written proof from the
source. It uses the invertibility of $\sigma-1$ on $\mathfrak q$, which holds
by regularity, so that the leading symbol of $(R_{\sigma X}-L_X)$ is the
linear form of $(\sigma-1)X$. The leading terms of the images of the
generators therefore run over a spanning family of the polynomial ring.
