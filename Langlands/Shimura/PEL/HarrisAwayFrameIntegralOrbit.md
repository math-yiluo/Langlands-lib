# Away frames with a prescribed integral image and the away levels they define

Let \(p\) be a natural number and \(\mathbb A^p_f=\) `PrimeToFiniteAdeles p`,
with retained places \(v\) (`PrimeToFinitePlace p`) lying over the primes
\(\ell=\) `placePrime p v`. This module describes the integral parts of
\(\mathbb A^p_f\otimes V\) and of the rational away Tate module through
their \(\ell\)-adic coordinates. It then builds away level structures of
an integral Harris tuple from away frames that carry a fixed lattice onto
a fixed integral structure, as in the prime-adic orbit comparison of
`Langlands/Shimura/PEL/HarrisKottwitzPrimeFrameOrbit.lean`.

## Integral parts read off from coordinates

- `Langlands.Global.PrimeToFiniteAdeleCoordinates.awayIntegralSource p L`:
  for a \(\mathbb Z\)-submodule \(L\) of a rational vector space \(V\),
  the additive subgroup of \(\mathbb A^p_f\otimes V\) of the vectors whose
  \(\ell\)-adic coordinate `padicEvalTensor p v x` lies in the
  \(\mathbb Z_\ell\)-span of \(L\) at every retained place \(v\)
  (`mem_awayIntegralSource`).
- `Langlands.GroupScheme.Tate.AwayPlace.awayIntegralImage G T p`: for a
  commutative group scheme \(G\) over \(S\) and \(T\) over \(S\), the
  additive subgroup of the rational away Tate module of the elements whose
  \(\ell\)-adic coordinate `tateEval G T p v z` lies in the image of the
  integral \(\ell\)-adic Tate module at every retained place
  (`mem_awayIntegralImage`).
- `mem_awayIntegralImage_iff_of_tateEval`: let a map
  \(e:\mathbb A^p_f\otimes V\to\) `RationalAway G T p` have \(\ell\)-adic
  coordinates \(\mathrm{tateEval}_v(e\,x)=f_v(\mathrm{padicEvalTensor}_v\,x)\),
  where at every retained place \(f_v^{-1}(I_v)=L_v\), with \(I_v\) the
  image of the integral \(\ell\)-adic Tate module (`hframe`) and \(L_v\)
  the \(\mathbb Z_\ell\)-span of \(L\). Then
  \(e(x)\in\) `awayIntegralImage G T p` if and only if
  \(x\in\) `awayIntegralSource p L`; that is, the integral away source is
  the preimage of the integral away image under \(e\). This is a preimage
  criterion only: neither the hypotheses nor the conclusion say that a map
  is onto its integral target. The proof compares the two conditions place
  by place.

## Orbits and precomposition

The setting is that of `Langlands/Shimura/PEL/HarrisKottwitzPrimeToLevel.lean`:
\(D\) a central simple unitary datum with Hodge PEL form and charts \(C\),
the source \(V=\mathbb A^p_f\otimes_{\mathbb Q}A\), the tame group
`TameGroup D p` acting on \(V\) by right multiplication
\(x\mapsto x\cdot g\) (`g.unop.val.1`), and tame levels \(U\)
(`TameLevel D p`) with their right orbits `TameOrbit U M` of maps
\(V\to M\).

- `TameOrbit.mk_eq_mk_iff`: two maps \(e,e':V\to M\) give the same
  \(U\)-orbit exactly when \(e'(x)=e(x\cdot g)\) for some \(g\in U\).
- `AwayFrame.precomp f g`: for an away frame \(f\) of an integral Harris
  tuple \(X\) at a geometric point \(a\) (`X.AwayFrame hAway compatibility a`)
  and a tame point \(g\), the frame \(x\mapsto f(x\cdot g)\). It is the
  precomposition of \(f\) with the similitude of right multiplication by
  \(g\), through `harrisPrimeToScalarExtensionContinuousEquiv`
  (`AwayFrame.precomp_apply`).
- `awayFrames_congr_iff U Λ k hU T f f' hf hf'`: suppose the elements of
  \(U\) are exactly the tame points \(g\) whose right multiplication
  preserves an additive subgroup \(\Lambda\subseteq V\)
  (\(x\cdot g\in\Lambda\iff x\in\Lambda\)) and is congruent to the
  identity on \(\Lambda\) modulo \(k\) (\(x\cdot g-x\in k\Lambda\) for
  \(x\in\Lambda\)). Let two away frames \(f,f'\) at \(a\) both carry
  \(\Lambda\) exactly onto an additive subgroup \(T\) of the away Tate
  module. Then \(f'(x)-f(x)\in kT\) for all \(x\in\Lambda\) exactly when
  \(f'=\) `AwayFrame.precomp f g` for some \(g\in U\).

  Proof: any two frames differ by precomposition with a similitude
  (`FormIso.exists_precomp_eq`), and every similitude is right
  multiplication by a tame point (surjectivity of
  `harrisPrimeToScalarExtensionContinuousEquiv`). If \(f'(x)=f(x\cdot g)\),
  then \(g\) preserves \(\Lambda\) because \(f\) and \(f'\) carry
  \(\Lambda\) exactly onto \(T\). The congruence
  \(f'(x)-f(x)=k\,t\) with \(t\in T\) pulls back along \(f\) to
  \(x\cdot g-x=k\,f^{-1}(t)\) with \(f^{-1}(t)\in\Lambda\). Conversely,
  \(x\cdot g-x=k\,y\) with \(y\in\Lambda\) gives
  \(f(x\cdot g)-f(x)=k\,f(y)\) with \(f(y)\in T\).

## Away levels from frames

Let \(p\) be prime and \(X\) an integral Harris tuple over a quasi-separated, locally
noetherian scheme \(S\), with `hAway` and `compatibility` as in
`AwayLevel`. Let \(U\), \(\Lambda\), \(k\) and `hU` be as in
`awayFrames_congr_iff`. The data of `awayLevelOfFrames X hAway compatibility U Λ k hU T frame hframe hpath hcong`
are:

- `T a`: an additive subgroup of the away Tate module at each geometric
  point \(a\);
- `frame a`: an away frame at each \(a\), carrying \(\Lambda\) exactly
  onto `T a` (`hframe`);
- `hpath`: transport `X.awayPath c` along every finite étale path \(c\)
  from \(a\) to \(a'\) carries `T a` exactly onto `T a'`;
- `hcong`: for every such path and \(x\in\Lambda\), the transport of
  `(frame a) x` differs from `(frame a') x` by an element of
  \(k\cdot\)`T a'`.

The result is the away level structure `X.AwayLevel hAway compatibility U`
whose orbit at \(a\) is the \(U\)-orbit of `frame a`
(`awayLevelOfFrames_orbit`). It is represented by `frame a`. For the
transport condition, the transported frame `AwayFrame.pathEquiv c (frame a)`
carries \(\Lambda\) exactly onto `T a'` by `hpath` and is congruent to
`frame a'` modulo \(k\) by `hcong`. By `awayFrames_congr_iff` it is
`frame a'` precomposed with a point of \(U\), so by `TameOrbit.mk_eq_mk_iff`
both have the same orbit.

`awayLevelOfFrames_orbit_eq`: any other away frame at \(a\) that carries
\(\Lambda\) exactly onto `T a` and is congruent modulo \(k\) on
\(\Lambda\) to `frame a` has the same orbit. The orbit at \(a\) therefore
depends only on `T a` and the class of the frame modulo \(k\).

## Origin

In R. Kottwitz, Points on some Shimura varieties over finite fields,
J. Amer. Math. Soc. 5 (1992), §5, pp. 390–391, a prime-to-\(p\) level
structure on an abelian scheme \(A\) over a connected base \(S\) is a
\(K^p\)-orbit of similitudes
\(V\otimes\mathbb A^p_f\to H_1(A_s,\mathbb A^p_f)\) of skew-Hermitian
\(B\)-modules at a geometric point \(s\), fixed by \(\pi_1(S,s)\). The
Library formalizes this as `AwayLevel`, with an orbit at every geometric
point and equality after transport along finite étale paths. This module
is derived content. When \(K^p\) is the stabilizer of a lattice together
with a congruence condition modulo \(k\), it describes such orbits by
frames that carry the lattice onto a fixed integral structure and are
determined modulo \(k\). It also describes the integral parts of the
adelic modules through their \(\ell\)-adic coordinates, so that frames
assembled from \(\ell\)-adic frames can be checked place by place.
