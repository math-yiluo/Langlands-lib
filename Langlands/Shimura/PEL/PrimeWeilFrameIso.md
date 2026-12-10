# Integral prime-adic Weil frames along isomorphisms of abelian schemes

Let \(A\) and \(A'\) be abelian schemes over the same scheme \(S\), and let
\(c\colon A'\xrightarrow{\sim}A\) be an isomorphism. Suppose \(c\) carries a
homomorphism \(\lambda\colon A\to A^\vee\) back to
\(\lambda'\colon A'\to A'^\vee\), meaning \(\lambda'=c^\vee\circ\lambda\circ c\).
Suppose also that \(c\) intertwines two rational actions of a
\(\mathbb Q\)-algebra \(B\). This module shows that the prime-adic Tate map of
\(c\) identifies the prime-adic Weil frames of \(A'\) at a point with those of
\(A\) at the same point. The identification preserves and reflects the two
conditions of the module `PrimeWeilFrameLift`. The first is integrality for a
lattice. The second is reduction to torsion sections, when \(c\) carries the
sections of \(A'\) to those of \(A\). So the lift conditions
`HasIntegralPrimeFrame` and `HasIntegralPrimeFrameReducingTo` hold for
\(A'\) at a geometric point exactly when they hold for \(A\) at that point.
The module `PrimeWeilFrameBaseChange` treats the same conditions under base
change of the scheme.

## The Weil form along a homomorphism

`primeRationalWeilAlongHom0BilinearMap_rationalMap P WA WB compatibility T p f lam x y`
works over a quasi-separated scheme \(S\) in any universe. It takes abelian
schemes \(A\) and \(B\) with dual witnesses `WA` and `WB`, an object \(T\)
over \(S\), a prime \(p\), an actual homomorphism \(f\colon A\to B\) and
\(\lambda\colon B\to B^\vee\). It states that
\[
  e_{p,\lambda}\bigl(f_*x,\,f_*y\bigr)
    = e_{p,\;f^\vee\circ\lambda\circ f}(x,y)
\]
for \(x,y\) in the rational \(p\)-adic Tate module of \(A\) at \(T\). Here
\(e_{p,\mu}\) is the Library's prime-adic Weil form along \(\mu\)
(`primeRationalWeilAlongHom0BilinearMap`) and \(f_*\) is
`Tate.PrimeAdic.rationalMap T p f`. In Lean,
\(f^\vee\circ\lambda\circ f\) is `f ≫ lam ≫ WA.map P WB f`, where
`WA.map P WB f : B^∨ ⟶ A^∨` is the dual homomorphism.

The proof reduces to the full rational Tate modules. It uses the surjectivity
of the prime extraction `Tate.PrimeComparison.rationalFullToPrime`, which is
compatible with homomorphisms and with the Weil forms. On full rational Tate
modules it applies the Library's `rationalWeilBilinearMap_rationalHomMap`,
which says \(e(f_*x,z)=e(x,f^\vee_*z)\) for the Weil pairing of \(B\) and of
\(A\). It then applies the Library's `dualHom0_tmul`, which computes the
rational dual of \(f\), and the composition law `Tate.rationalMap_comp`. The
proof follows that of `primeWeilAlongHom0_adjoint` in the module
`WeilPrimeAdjunction`, which treats endomorphisms of a single abelian scheme.

## The tensor-algebra action and integral images

Let \(i\colon B\to\operatorname{End}^0(A)\) and
\(i'\colon B\to\operatorname{End}^0(A')\) be homomorphisms of
\(\mathbb Q\)-algebras. The hypothesis `hi` states
\(c\circ i'(d)=i(d)\circ c\) in the rationalized category for every
\(d\in B\). In Lean the morphism \(c\) there is `Rationalization.inclusion.map`
applied to `c.hom`. Both rational Tate modules are
\(B\otimes_{\mathbb Q}\mathbb Q_p\)-modules by `primeTateAlgebraModule`.

- `rationalMap_primeTateAlgebraAction T p i i' c hi a x` holds for any actual
  homomorphism \(c\colon A'\to A\) satisfying `hi`. It states that
  \(c_*\) intertwines the actions of \(a\in B\otimes\mathbb Q_p\). On a pure
  tensor this is `primeTateAlgebraAction_tmul` together with the composition
  law `Tate.PrimeAdic.rationalHomMap_comp`; the general case follows by
  additivity.
- `primeTateAlgebraIso T p i i' c hi` is \(c_*\), for an isomorphism \(c\), as
  a \(B\otimes\mathbb Q_p\)-linear equivalence. Its inverse is
  \((c^{-1})_*\). The lemma `primeTateAlgebraIso_apply` records the value on
  elements.
- `rationalMap_mem_integralImage_iff_of_iso T p c x` states that \(c_*x\) lies
  in the image of the integral \(p\)-adic Tate module of \(A\) if and only if
  \(x\) lies in that of \(A'\). Both directions use the Library's
  `GroupScheme.Tate.PrimeAdic.rationalMap_mem_integralImage`, once for \(c\)
  and once for \(c^{-1}\).

## Frames

From here on \(S\) is a quasi-separated scheme in universe 0, as in
`PrimeWeilFrameLift`. The data are the following.

- `P : Prerequisites` is the Library's bundle of statements about pullback,
  tensor products and Picard-zero bundles. `compatibility` is the finite Weil
  transition compatibility.
- `W : DualWitness A` and `W' : DualWitness A'` give the dual abelian
  schemes.
- \(c\colon A'\xrightarrow{\sim}A\), \(\lambda\colon A\to A^\vee\) and
  \(\lambda'\colon A'\to A'^\vee\). The hypothesis `hlam` is
  `lam' = c.hom ≫ lam ≫ W'.map P W c.hom`. This is the form of the
  polarization condition in the Library's `PolarizedIso` and in
  `globalCompatibleAction_iso`.
- \(B\), \(i\), \(i'\) and `hi` are as above. \(V\) is a \(B\)-module with a
  \(\mathbb Q\)-bilinear form \(\psi\).

`PrimeWeilHom0Frame.isoEquiv … hlam hi s` is an equivalence between two sets
of frames at a point \(s\colon\operatorname{Spec}\Omega\to S\), for a field
\(\Omega\). On one side are the `PrimeWeilHom0Frame`s of \(A'\) for \(i'\) and
\(\lambda'\); on the other, those of \(A\) for \(i\) and \(\lambda\). It is
`FormIso.transport` along `primeTateAlgebraIso` at \(s\), with the identity on
the rational Tate twist of \(\Gamma(\operatorname{Spec}\Omega)\). The
compatibility of the forms is the first theorem above applied to \(c\),
combined with `hlam`. The lemma `PrimeWeilHom0Frame.isoEquiv_apply` says that
the image of a frame \(\xi\) sends \(x\in\mathbb Q_p\otimes V\) to
\(c_*\xi(x)\).

- `PrimeWeilHom0Frame.isIntegralFor_isoEquiv_iff` states that the image of
  \(\xi\) is integral for a lattice \(\mathrm{Lat}\subseteq V\)
  (`PrimeWeilHom0Frame.IsIntegralFor`) if and only if \(\xi\) is. At each
  \(x\) this is `rationalMap_mem_integralImage_iff_of_iso`.
- `PrimeWeilHom0Frame.reducesTo_isoEquiv_iff … N b wl' wl hw` takes vectors
  \(b\colon\operatorname{Fin}(2g)\to V\) and tuples `wl'` and `wl` of global
  \(p^N\)-torsion sections of \(A'\) and \(A\). The hypothesis `hw` is
  `mapTuple c.hom wl' = wl`. The theorem states that the image of \(\xi\)
  reduces to `wl` at \(b\) (`PrimeWeilHom0Frame.ReducesTo`) if and only if
  \(\xi\) reduces to `wl'` at \(b\). The integral witnesses correspond under
  the integral Tate maps `Tate.PrimeAdic.map` of \(c\) and \(c^{-1}\). Their
  level-\(p^N\) coordinates correspond under the injective map
  `levelIsoLinear c`. The Library's `fibreTuple_map` says that the value at
  \(s\) of a section carried by \(c\) is the image under \(c\) of its value.

## Geometric points

- `hasIntegralPrimeFrame_iso_iff … hlam hi Lat a` states that, at a geometric
  point \(a\) of \(S\) (a `HarrisGeometricPoint S`), `HasIntegralPrimeFrame`
  holds for \(A'\) with \(i'\) and \(\lambda'\) if and only if it holds for
  \(A\) with \(i\) and \(\lambda\).
- `hasIntegralPrimeFrameReducingTo_iso_iff … hlam hi Lat N b wl' wl hw a`
  states the same for `HasIntegralPrimeFrameReducingTo`, with `wl'` on the
  \(A'\) side and `wl` on the \(A\) side.

Both theorems move frames along `PrimeWeilHom0Frame.isoEquiv` and its inverse
and apply the two preceding theorems.

## References

- R. E. Kottwitz, *Points on Some Shimura Varieties over Finite Fields*,
  J. Amer. Math. Soc. **5** (1992), §5, printed pp. 390–391. The moduli
  problem there consists of isomorphism classes of abelian schemes with
  polarization, endomorphism action and level structure, so any condition
  imposed on its objects must be invariant under isomorphisms of such data.
  This module proves that invariance for one prime \(p\) and the two
  conditions above: integral frames at \(p\), and their reduction to global
  torsion sections.
