# Global Tate–Nakayama duality for the adelic quotient of a torus

`globalTorusTateNakayama` proves `GlobalTorusTateNakayamaStatement`, the normalized form
of (2.1.1) of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §2,
pp. 373–374. For every torus $T$ over a number field $F$, the group
$H^1(F,\,T(\bar F\otimes_F\mathbb A_F)/T(\bar F))$ (`TorusAdeleH1 F T`) is finite, and there
is a unique isomorphism

$$
e:\ H^1\big(F,\,T(\bar F\otimes_F\mathbb A_F)/T(\bar F)\big)\ \simeq\
\operatorname{Hom}\big(\pi_0(\widehat T^{\Gamma}),\mathbb C^\times\big)
$$

such that $e(y)$ takes the value $v$ at the component of a fixed dual point $\kappa$ exactly
when `HasAdelicTorusValue F T y κ v` holds.

The proof follows the classical route (cup product with the global fundamental class,
then evaluation of idele classes at cocharacters) and is spread over the helper modules
listed below. The proof here only combines their final result with the
component-group duality of `ComponentsProof`.

## The final step

1. `split_larger` gives a finite Galois splitting field $E_0\subseteq\bar F$ of $T$, so $T$
   splits over $\bar F$ and the geometric cocharacter lattice is finitely generated.
2. `componentDuality (geometricAction F T)` gives that the torsion of the coinvariants of
   the geometric cocharacters is finite, together with an isomorphism $r$ from `Components`
   to the characters of that torsion group, characterized by
   $r(\mathrm{component}\,\kappa)=$ `torsionRestriction` $\kappa$.
3. `exists_geometric_duality` (module `GlobalTateNakayamaExhaust`) gives an isomorphism
   $D$ from that torsion group to `TorusAdeleH1 F T` with
   `HasAdelicTorusValue F T y κ v` $\iff$ `torsionRestriction` $\kappa\,(D^{-1}y)=v$.
4. Finiteness of `TorusAdeleH1 F T` is transported along $D$.
5. $e$ is $D^{-1}$, followed by double duality of the finite abelian torsion group
   (`CommGroup.monoidHomMonoidHomEquiv`, available since $\mathbb C$ contains enough roots
   of unity), followed by precomposition with $r$. Then
   $e(y)(\mathrm{component}\,\kappa)=$ `torsionRestriction` $\kappa\,(D^{-1}y)$, which gives
   the evaluation rule.
6. Uniqueness: `component` is surjective (it is a quotient map), so any $e'$ with the same
   evaluation rule agrees with $e$ on every component.

## The helper modules

- `GlobalTateNakayamaPairing`: a cohomological comparison lemma. If the norm-zero tensor
  classes of $x\in D$ and $x'\in D'$ correspond under inflation, with two-cocycles related as
  in the inflation property of fundamental classes, then every fixed character takes the
  same value at $x'$ and at the image of $x$. The proof pairs with an exponential boundary.
- `GlobalTateNakayamaLevel`: evaluation $C_E\otimes X_*(T_E)\to T(\bar F\otimes\mathbb A_F)/T(\bar F)$,
  its equivariance, and the induced map on first cohomology.
- `GlobalTateNakayamaFixed`: this evaluation is injective, and its image contains the points
  fixed by $\mathrm{Gal}(\bar F/E)$ (by Hilbert's Theorem 90 for the split torus over $E$).
- `GlobalTateNakayamaTower`: values of cocharacters are unchanged by extension along a
  tower of fields.
- `GlobalTateNakayamaChange`: compatibility of evaluation with enlarging the splitting field,
  and level independence of the classes attached to torsion coinvariants.
- `GlobalTateNakayamaClass`: the arithmetic fundamental class satisfies Tate's conditions,
  so the finite tensor description of `FiniteTensorProof` gives the class map
  $(X_*(T_E)_{\mathrm{Gal}(E/F)})_{\mathrm{tors}}\simeq H^1(\mathrm{Gal}(E/F),C_E\otimes X_*(T_E))$;
  composed with evaluation, this is the level-$E$ Tate–Nakayama map. The module also proves
  injectivity, independence of $E$, and the transport to geometric cocharacters.
- `GlobalTateNakayamaExhaust`: every class comes from a splitting level, the explicit
  cocycle witnesses for `HasAdelicTorusValue`, and `exists_geometric_duality`.

The proof uses no counting argument: surjectivity comes from exhaustion by splitting
levels together with independence of the level, and injectivity from Hilbert's Theorem 90.
