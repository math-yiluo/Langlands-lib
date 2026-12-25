# Cancelling the local choices in the central product

`descentCentralProduct` proves `DescentCentralProductStatement`, the
calculation in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.7.6, pp. 885–886. Write
\(\delta y(\sigma)=y\,\sigma(y)^{-1}\) for `boundary`, and \(\pi\), \(b\),
\(c\) for the three maps of a `DescentCover`.

## One cancellation

`cancel_factors` is the algebra used twice. Let \(b\colon B\to S\) be a
homomorphism from a commutative group with central image. If
\(xx'=x''\) in \(S\), then
\[
  (b(a)x)\,(b(a')x')\,(b(a'')x'')^{-1}=b(aa'/a'').
\]

## The global cycle

`global_cycle` builds the cycle \(t\). Put \(Y=c(z)\pi(y)\), and define
\(Y'\), \(Y''\) in the same way. Let \(v=zz'/z''\) and form
\(d=\delta y\,\delta y'\,(\delta y'')^{-1}\) pointwise.

1. `project_boundary` gives
   \(\pi(\delta y(\sigma))=c(\gamma_\sigma(z)/z)\,\delta Y(\sigma)\),
   because \(\sigma(c(z))=c(\gamma_\sigma(z))\) is central.
2. The hypothesis \(\delta Y\,\delta Y'=\delta Y''\) and
   `cancel_factors` for \(c\) give
   \(\pi(d(\sigma))=c(\gamma_\sigma(v)/v)\).
3. The field `preimage` of the cover therefore gives
   \(d(\sigma)=b(\xi(\sigma))\) for some chosen
   \(\xi(\sigma)\in B\). The composite \(b\circ\xi=d\) is locally
   constant, since every orbit map \(\sigma\mapsto\sigma(a)\) is
   (field `discrete`). As \(b\) is injective, \(\xi\) is locally
   constant too.
4. Every value \(\sigma(d(\tau))=b(\beta_\sigma(\xi(\tau)))\) is central.
5. `cocycle_defect` proves \(\sigma(d(\tau))\,d(\sigma)=d(\sigma\tau)\).
   By `cocycle_boundary`, \(\delta y(\sigma\tau)=\delta y(\sigma)\,
   \sigma(\delta y(\tau))\). So \(\sigma(\delta y(\tau))\) is the
   ratio \(\delta y(\sigma)^{-1}\delta y(\sigma\tau)\), and by the
   commutation hypothesis it commutes with \(\delta y'(\sigma)\).
   Expanding \(d(\sigma\tau)\) now isolates the central factor
   \(\sigma(d(\tau))\).
6. Injectivity of \(b\) turns step 5 into the cycle equation
   \(\beta_\sigma(\xi(\tau))\,\xi(\sigma)=\xi(\sigma\tau)\) with trivial
   first component. Injectivity of \(c\), the field `square`
   (\(\pi\circ b=c\circ g\)) and step 2 give
   \(\gamma_\sigma(v)=g(\xi(\sigma))\,v\).

Thus \(t=(1,\xi,v)\) is a cycle, and \(b(\xi(\sigma))=d(\sigma)\).

## Localization on cycles

`local_product` compares \(rr'/r''\) with `L.cycles t` component by
component.

- The first components are \(1\) by `DescentCover.IsPair`.
- By `DescentCover.IsPair` the last components are
  \(L_c(z)/w\), \(L_c(z')/w'\) and \(L_c(z'')/(ww')\), where \(L_c\) is
  the map `L.c` of centres. Their ratio is \(L_c(zz'/z'')=L_c(v)\).
- For the middle components apply the injective map \(b\) of the local
  cover. The fields `squareB` and `actSC` of the localization turn the
  image of \(\xi(\rho(\sigma))\) into
  \(\delta(\mathrm{sc}\,y)\,\delta(\mathrm{sc}\,y')\,
  \delta(\mathrm{sc}\,y'')^{-1}\) at \(\sigma\). `solve_pair` rewrites
  the defining equation of a pair \((y,x)\) with cochain \(r\) as
  \(\delta y(\sigma)=b(r(\sigma))\,\delta x(\sigma)\), using that
  \(b(r(\sigma))\) is central.

`local_cancellation` proves
\[
  \delta(ik)\,\delta(i'k')=\delta(ii'k'k).
\]
It rests on `mul_boundary`: if \(x\) commutes with every value of
\(\delta y\), then \(\delta(xy)=\delta x\,\delta y\). Indeed, applying
\(\sigma\) to the commutation of \(x\) with
\(\delta y(\sigma^{-1})\) shows that \(\sigma(x)\) commutes with
\(\delta y(\sigma)^{-1}\). This applies to \(k\) and \(k'\), whose
boundaries are central, and to \(i,i'\) by the hypothesis on \(i\).
Centrality of \(\delta k(\sigma)\) then moves it past the remaining
factors. With this identity the second use of `cancel_factors`, now for
the local \(b\), shows that the ratio of the three middle components is
the localization of \(\xi\).

## Localization on classes

`DescentLocalization.onH0` is the map of quotients induced by
`DescentLocalization.cycles`. Since `classOf` is a homomorphism, the
ratio of the three local classes is the class of \(rr'/r''\). By the
cycle identity this equals `L.onH0 (D.classOf t)`.
