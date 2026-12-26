# The localization kernel of a dual torus at a finite Galois level

Let $F$ be a number field, $\Gamma=\operatorname{Gal}(\bar F/F)$, and let $\rho$ be an action
of $\Gamma$ on an abelian group $M$ with open kernel. `Coefficient.kerOne ρ hρ` is
$\ker^1(F,Z)$ for $Z=\operatorname{Hom}(M,\mathbb C^\times)$ with the contragredient action
(`Coefficient.centreRep`): the continuous classes in $H^1(\Gamma,Z)$ that vanish at every
finite and every real place, in the sense of Kottwitz, *Stable trace formula: cuspidal
tempered terms* (1984), §3.4.1, p. 621. The module
`Langlands.Stabilization.Elliptic.KerOneFiniteLevel` describes this group through a finite
Galois extension $E/F$ inside $\bar F$ whose Galois group $G=\operatorname{Gal}(E/F)$ carries
the action: it identifies $\ker^1(F,Z)$ with the classes of crossed homomorphisms
$G\to\operatorname{Hom}(X,\mathbb C^\times)$ that are trivial on every decomposition subgroup,
in the notation of [Characters of first group homology](../../Cohomology/GroupHomologyCharacterDuality.md).

## Detection by Frobenius elements

`pointwise_coboundary` repeats the argument of `Coefficient.kerOneFacts`. Let $A$ be a smooth
integral representation of $\Gamma$, $H$ an open subgroup acting trivially on $A$ and $c$ a
cocycle whose class lies in `absoluteSha`. Then for every $g\in\Gamma$ there is $b$ with
$c(g)=gb-b$. Indeed, the open set of $s$ with $g^{-1}s\in H$ and $c(s)=c(g)$ contains a
conjugate of a geometric Frobenius at some finite place, by the density of such conjugates
(`dense_conjugates_globalGeometricFrobenius_degreeOne`); local triviality at that place gives
the equation at the Frobenius, and $g$ acts on $A$ as that element does. Consequently
(`val_eq_zero_of_mem`) $c$ vanishes on $H$.

`val`, `val_mul`, `val_add`, `val_zero`, `cocycles_ext`, `toCocycle` and
`map_cohomologyπ_eq_zero_iff` are the explicit degree-one interface used here: a cocycle is
determined by its values $c(g)$, every locally constant crossed homomorphism is a cocycle,
and the restriction of a class along a continuous homomorphism $\varphi$ vanishes exactly
when $c(\varphi(\tau))=\varphi(\tau)b-b$ for one $b$ and all $\tau$.

## The finite level

Fix a number field $E$ with $F\to E\to\bar F$ and $E/F$ Galois.

- `res E` is restriction $\Gamma\to G$ (`AlgEquiv.restrictNormalHom`); it is surjective
  (`res_surjective`) and its kernel is open (`isOpen_ker_res`), so every function of
  `res E σ` is locally constant (`isLocallyConstant_comp_res`).
- `decomp E` assigns to a finite place $v$, and to a real place $w$, the image in $G$ of the
  decomposition map of the standard embedding (`PlaceEmbeddings.standard`), the same maps as
  in `GaloisCohomology.absoluteSha`.
- Let $X$ be a representation of $G$ and $e:X\to M$ an additive bijection with
  $e(\operatorname{res}(\sigma)x)=\rho(\sigma)e(x)$ (hypothesis `he`). `inflateFun`,
  `inflateCocycle` and `inflateH1` inflate a crossed homomorphism $z$ of $G$ to the cocycle
  $\sigma\mapsto z(\operatorname{res}\sigma)\circ e^{-1}$ of $\Gamma$. `asLin` and `ofLin` view
  elements of `centreRep ρ` as maps $M\to\mathbb C^\times$ and back.

## Results

- `inflateH1_injective`: inflation is injective on classes, since $\operatorname{res}$ is
  surjective and $e$ is bijective.
- `local_zero_of_res` and `res_of_local`: along any decomposition map $\varphi$, the restriction
  of the inflated class vanishes exactly when $z$ is a coboundary on the image of
  $\operatorname{res}\circ\varphi$. Hence `inflateH1_mem_kerOne`: classes trivial on every
  `decomp E` subgroup inflate into `kerOne ρ hρ`.
- `exists_of_mem_kerOne`, assuming `hE : (res E).ker ≤ ρ.ker`: every class of `kerOne ρ hρ` is
  such an inflation. By the detection above a representative vanishes on the kernel of
  $\operatorname{res}$, hence depends only on the restriction to $E$; reading it on lifts
  gives a crossed homomorphism of $G$, and local triviality gives triviality on the
  decomposition subgroups. `ker_res_le_centre` transfers `hE` to the dual representation.
- `kerOneEquiv hρ he hE`: the resulting additive equivalence between
  `CharacterDuality.sha X (Additive ℂˣ) (decomp E)` and `kerOne ρ hρ`, with
  `kerOneEquiv_apply` giving its value.

## Provenance

The finiteness argument of `Coefficient.kerOneFacts` (detection of local triviality on
Frobenius conjugates) is followed for `pointwise_coboundary`. The reduction to the finite
level is derived from it: a class trivial on every decomposition group is trivial on the open
subgroup fixing $E$, so it is inflated from $G$ (inflation and restriction in degree one,
the exact sequence $0\to H^1(G/H,A^H)\to H^1(G,A)\to H^1(H,A)$ of Serre, *Galois
Cohomology* (1997), Chapter I, §2.6 (b), printed p. 15 (PDF p. 23), written here with
explicit cocycles).
