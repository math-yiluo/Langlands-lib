# A reference integral that does not vanish

The comparison identity \(J \cdot \kappa = \Lambda_S \cdot \beta\) of
`Langlands.Covering.KazhdanPatterson.KPPlaceSetJacquetSwap`
(`kpJacquetIntegral_mul_eq_kpPlaceSetWhittakerIntegral_mul`) determines the Jacquet integral \(J\)
from the integral \(\Lambda_S\) over \(\widetilde G_{\mathbb A}(S)\) only when \(\kappa \neq 0\).
This module shows that the auxiliary function \(a'\) in that identity can be chosen so that
\(\kappa \ne 0\), under hypotheses that hold once \(S\) is large enough. It also proves that a
continuous character of the adeles is trivial on the adeles vanishing on a suitable finite set of
places and integral elsewhere, which is how such an \(S\) is found. Kazhdan and Patterson,
*Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2, normalize the spherical vectors away from
\(S\) by their value \(1\) at the identity (p. 119, definition of \(V(S)\)), and on p. 120 they
write the Whittaker coefficient \(\Psi^*\) of the Eisenstein series as a sum over torus cosets, each
summand being a product over all places of full local Jacquet integrals. Those full local integrals
outside \(S\) need not equal \(1\). What is proved here is narrower. Let \(S\) be a finite set of
places containing every archimedean place, with every place outside \(S\) tame; let the local
factors \(\Phi_v\) equal \(1\) on the lifted levels for \(v \notin S\); let the character \(\psi\) be
trivial on the adeles that vanish on \(S\) and are integral elsewhere; and let the components of
\(x_b\) lie in the lifted levels at every place outside \(S\). Then for coordinates \(Y\) integral
outside \(S\), the integrand of the factor outside \(S\), evaluated at \(Y - 1_S \cdot Y\), takes
the value \(1\) (`kpAwayWhittakerFactor_sub_smul_eq_one`). This pointwise value and the box
indicator built from it are internal steps toward the split-integral comparison, and no statement
here is a literature statement formalized verbatim.

Notation: `KTheory.NumberFieldPlace K` is the set of places of \(K\), `kpAdeleEval v a` the
component at \(v\) of an adele \(a\), and `kpNumberFieldIntegralRings v` the ring
\(\mathcal O_v\) at a finite place (the whole completion at an archimedean place).
`integralFiniteAdeles K` is \(\prod_{w < \infty} \mathcal O_w\) inside the finite adeles; an adele
\(y\) has archimedean part `y.1` and finite part `y.2`. `kpPlaceSetIdempotent S` is the adele
\(1_S\) (component \(1\) at the places of \(S\), \(0\) elsewhere), acting on an adele or on a
coordinate vector by multiplication. `kpAwayIntegralAdeles S` is the subgroup of adeles integral
at every place outside \(S\) (from `KPPlaceSetJacquetSwap`).

`D` is restricted product cocycle data for \(\mathrm{GL}_r(\mathbb A_K)\) over the tame linear
levels, with a natural number \(n > 0\) (`NeZero n`) and a commutative coefficient group \(A\);
`hA` is the hypothesis \(a^n = 1\) for every \(a \in A\). A place is tame when it lies in
`kpNumberFieldTamePlaces n`. `D.liftedLevel v` is the lifted level subgroup of the local cover at
\(v\), `D.coverMap` maps families of local cover elements (`D.RestrictedLocalCovers`) to the
adelic cover, `D.restrictIn S x` is the family equal to \(x\) at the places of \(S\) and to \(1\)
elsewhere, and `kpNumberFieldAdelicProjection D` is the projection to
\(\mathrm{GL}_r(\mathbb A_K)\). `kpPlaceSetCover D S` is \(\widetilde G_{\mathbb A}(S)\).
`kpWeylUnipotentFamily D hA Z` is the family \(x_Z\) of canonical local lifts of the upper
unitriangular matrix with coordinates \(Z\) at the inversions of the longest permutation, and
`kpAwayWhittakerFactor D hA Φ S ν ψ a Z` is, with \(y\) = `D.restrictIn Sᶜ a * x_Z`, the product
of \(\prod_{v \notin S} \Phi_v(y_v)\), the Borel height character \(h_\nu\) of the projection of
`D.coverMap y`, and \(\overline\psi\bigl(\sum_i Z_{i,i+1}\bigr)\) (both defined in
`KPPlaceSetJacquetFactorization`). `kpPlaceSetSplitIntegral μ S a' c` is the integral
\(\int a'(1_S \cdot Y)\, c(Y - 1_S \cdot Y)\, dY\) for the product of copies of \(\mu\) on the
coordinates (from `KPPlaceSetJacquetSwap`).

## Definitions

- `kpAwayIntegralZeroAdeles S`: the additive subgroup of adeles \(a\) with \(a_v = 0\) for every
  \(v \in S\) and \(a_v \in \mathcal O_v\) for every \(v \notin S\).
- `kpReferenceBox U`: for a set \(U\) of archimedean adeles, the set of adeles with archimedean
  part in \(U\) and finite part in `integralFiniteAdeles K`.

## Results

- `mem_kpAwayIntegralZeroAdeles`: the defining membership condition.
- `kpAwayIntegralZeroAdeles_anti`: if \(T \subseteq S\), then
  `kpAwayIntegralZeroAdeles S` \(\le\) `kpAwayIntegralZeroAdeles T`.
- `exists_finset_addChar_eq_one_of_mem_kpAwayIntegralZeroAdeles`: for every continuous additive
  character \(\psi\) of the adeles with values in the unit circle there is a finite set \(T\) of
  places such that \(\psi(x) = 1\) for every \(x\) in `kpAwayIntegralZeroAdeles T`.
  Proof: the product \(\prod_v \mathcal O_v\), with the product topology, maps continuously to the
  adeles (`RestrictedProduct.isEmbedding_structureMap` followed by the identification
  `kpNumberFieldAdeleHomeomorph`), sending \(0\) to \(0\). The preimage under \(\psi\) of the open
  arc of half-width \(\pi/2\) around \(1\) (`Circle.centeredArc`) is a neighborhood of \(0\) in
  this product, so it contains a basic neighborhood restricting only finitely many coordinates
  (`nhds_pi`, `Filter.mem_pi`); let \(T\) be this finite set of places. Every element of
  `kpAwayIntegralZeroAdeles T` is the image of a point of that basic neighborhood (its coordinates
  in \(T\) are \(0\)), so \(\psi\) maps the whole subgroup into the arc. Since the subgroup is
  closed under multiples, every power of \(\psi(x)\) lies in the arc, and
  `Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two` gives \(\psi(x) = 1\).
- `snd_mem_integralFiniteAdeles_iff`: the finite part of an adele lies in
  `integralFiniteAdeles K` exactly when its component at every finite place lies in
  \(\mathcal O_w\).
- `mem_kpReferenceBox_iff_smul`: if \(S\) contains every archimedean place, an adele \(y\) lies in
  `kpReferenceBox U` exactly when \(1_S y\) lies in `kpReferenceBox U` and \(y\) lies in
  `kpAwayIntegralAdeles S`.
- `finite_mem_standardIntegral_of_forall_kpAdelicGLEval`: an adelic matrix whose local matrix
  `kpAdelicGLEval r v g` lies in \(\mathrm{GL}_r(\mathcal O_w)\) at every finite place \(w\) has
  finite part in `FiniteAdelicGL.standardIntegral K r`.
- `borelIwasawaHeightCharacter_coverMap_restrictIn_compl_eq_one`: let \(S\) be a finite set of
  places containing every archimedean place, with every place outside \(S\) tame, and let \(x\) be
  a family with \(x_v \in\) `D.liftedLevel v` for every \(v \notin S\). Then the Borel height
  character \(h_\nu\) of the projection of `D.coverMap (D.restrictIn Sᶜ x)` is \(1\) for every
  \(\nu\). Proof: by `projection_coverMap_restrictIn_compl` the projection is the image of an
  adelic matrix under `idempotentRestrict` for the idempotent \(1 - 1_S\), whose archimedean
  component is \(0\) because \(S\) contains the archimedean places; its local matrices are \(1\)
  at the places of \(S\) and, at a tame place outside \(S\), lie in
  \(\mathrm{GL}_r(\mathcal O_v)\) because the lifted level lies over the tame linear level. So the
  projection lies in `standardCompact K r`
  (`idempotentRestrict_mem_standardCompact_of_fst_eq_zero`), where the height character is \(1\)
  (`borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact`).
- `kpAwayWhittakerFactor_sub_smul_eq_one`: let \(S\) be a finite set of places containing every
  archimedean place, with every place outside \(S\) tame; let \(\Phi_v(k) = 1\) for every
  \(v \notin S\) and every \(k\) in `D.liftedLevel v`; let \(\psi\) be an additive character of
  the adeles with \(\psi = 1\) on `kpAwayIntegralZeroAdeles S`; and let \(x_b\) be a family with
  \((x_b)_v \in\) `D.liftedLevel v` for every \(v \notin S\). If every coordinate of \(Y\) lies in
  `kpAwayIntegralAdeles S`, then `kpAwayWhittakerFactor D hA Φ S ν ψ xb (Y - 1_S • Y)` \(= 1\).
  Proof: `restrictIn_compl_kpWeylUnipotentFamily` rewrites the family as the restriction to the
  complement of \(S\) of \(x_b\, x_Y\). Outside \(S\) the local unipotent lifts of \(Y\) lie in
  the lifted level (`kpUnipotentLocalFamily_mem_liftedLevel`, as the entries are integral), so
  every \(\Phi_v\) factor is \(1\) and the height factor is \(1\) by the previous result; the
  coordinates of \(Y - 1_S Y\) vanish on \(S\) and are integral outside \(S\), so minus the sum of
  the entries just above the diagonal lies in `kpAwayIntegralZeroAdeles S` and the character
  factor is \(1\).
- `exists_kpPlaceSetSplitIntegral_ne_zero`: under the hypotheses of
  `kpAwayWhittakerFactor_sub_smul_eq_one` (including `hA`), for every additive Haar measure
  \(\mu\) on the adeles (Borel \(\sigma\)-algebra) there is a function \(a'\) of the coordinates
  with
  \[
  \texttt{kpPlaceSetSplitIntegral}\ \mu\ S\ a'\ \bigl(1_G \cdot
  \texttt{kpAwayWhittakerFactor D hA Φ S ν ψ xb}\bigr) \neq 0,
  \qquad G = \{Z : \mathrm{coverMap}(x_Z) \in \widetilde G_{\mathbb A}(S)\}.
  \]
  This is the integral \(\kappa\) of `kpJacquetIntegral_mul_eq_kpPlaceSetWhittakerIntegral_mul`.
  Proof: choose a compact neighborhood \(C\) of \(0\) in the archimedean adeles and let \(B\) be
  `kpReferenceBox (interior C)`, an open neighborhood of \(0\) of finite measure (it lies in
  \(C \times \prod_w \mathcal O_w\), which is compact by `isCompact_integralFiniteAdeles`). Take
  for \(a'\) the indicator of the set \(B^W\) of coordinate vectors all of whose coordinates lie in
  \(B\). By `mem_kpReferenceBox_iff_smul`, \(Y \in B^W\) exactly when \(1_S Y \in B^W\) and every
  coordinate of \(Y\) is integral outside \(S\); by the coordinate criterion
  `coverMap_kpWeylUnipotentFamily_(sub_)mem_kpPlaceSetCover_iff` the latter means
  \(Y - 1_S Y \in G\), and then the factor outside \(S\) is \(1\) by
  `kpAwayWhittakerFactor_sub_smul_eq_one`. So the integrand is the indicator of \(B^W\), and the
  integral is the measure of \(B^W\) for the product measure, which is positive (an open set
  containing \(0\)) and finite (a finite product of finite measures).
