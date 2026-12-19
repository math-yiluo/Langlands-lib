# Generic points of a group as points of the coordinates of an integral model

The module `Langlands.GroupScheme.IntegralModel.ModelPointTransport`
(namespace `Langlands.GroupScheme.IntegralModel`) compares points of a group
\(G\) over the fraction field \(K\) of a domain \(R\) with points of an
integral model `M : IntegralModel R K G`. The points of the model are read
in its chosen coordinate algebra. For a \(K\)-algebra \(L\), viewed as an
\(R\)-algebra through \(R\to K\to L\), the module builds a group isomorphism
\[
\Theta_L = \texttt{M.modelTransport L} :\ G(L)\ \simeq\
\mathcal F_M(L),
\]
where \(\mathcal F_M\) = `AffineCoordinates.functor M.group` is the
corepresented point functor of the model. It proves that \(\Theta\) is
natural in \(L\), that it carries the centralizer and the dynamic unipotent
subgroup of the generic cocharacter into those of the model's cocharacter,
and how it treats Lie kernel points. Over a field these are the expected
facts: the generic fibre of the model is \(G\), and both the centralizer
and the dynamic unipotent subgroup of a cocharacter commute with base
change.

## Definitions

- `isoPointEquiv i A`: an isomorphism \(i\colon H\cong H'\) of group schemes
  gives a group isomorphism \(H(A)\simeq H'(A)\) of affine points.
- `coordPointEquiv A`: for an \(R\)-algebra \(A\), the affine points
  \(M(A)\) of the model group are identified with \(\mathcal F_M(A)\). This
  composes `isoPointEquiv` for the inverse of
  `AffineCoordinates.groupSchemeIso M.group` with
  `Corepresented.affinePointsEquiv`.
- `modelTransport L`: the composite of `M.modelPointEquiv L`
  (\(G(L)\simeq M(L)\), through the generic isomorphism of the model and the
  pullback adjunction) with `coordPointEquiv`.

## Results

*Naturality.*

- `modelPointEquiv_map`: for a \(K\)-algebra map \(\varphi\colon L\to L'\),
  `modelPointEquiv` commutes with the induced maps on points (using
  \(\varphi\) as an \(R\)-algebra map on the model side).
- `Hom.modelPointEquiv_comp`: `modelPointEquiv` is natural for a morphism
  of integral models `ψ : M.Hom N f` lying over \(f\colon G\to H\). The
  proof uses the compatibility `ψ.generic_comm` of \(\psi\) with the generic
  isomorphisms.
- `coordPointEquiv_naturality` (from
  `Corepresented.affinePointsEquiv_naturality`) and `modelTransport_map`:
  \(\Theta_{L'}(\varphi_*p) = \mathcal F_M(\varphi)(\Theta_L p)\).

*Subgroups.* Let \(\chi\) be a cocharacter of the model and
\(\lambda\) = `Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫
M.genericIso.hom` the corresponding cocharacter of \(G\).

- `modelPointEquiv_mem`: suppose a point \(p\in G(L)\) maps into the base
  change to \(K\) of a subgroup functor \(Q\) of the model, through the
  inverse generic isomorphism. Then its model point lies in \(Q(L)\). The
  model point is the base-change point (`baseChangePointsEquiv`) composed
  with a morphism of test schemes, and \(Q\) is stable under that
  composition.
- `modelPointEquiv_mem_centralizer` and `modelPointEquiv_mem_unipotent`: if
  \(p\) lies in the centralizer, respectively in the dynamic unipotent
  subgroup, of \(\lambda\), then its model point lies in the corresponding
  subgroup of \(\chi\). This combines `Dynamic.centralizer_baseChange` and
  `Dynamic.unipotent_baseChange` with the transport of these subgroups
  along the inverse generic isomorphism (`Dynamic.centralizer_le_comap`,
  `Dynamic.unipotent_le_comap`, `Dynamic.comp_hom_comp_inv`).
- `coordPointEquiv_mem_centralizer` and `coordPointEquiv_mem_unipotent`:
  `coordPointEquiv` carries the centralizer, respectively the dynamic
  unipotent subgroup, of \(\chi\) into
  `Corepresented.affineSubgroups` of the same subgroup for the
  corepresented cocharacter `Dynamic.Affine.cocharacter χ`.
- `modelTransport_mem_centralizer` and `modelTransport_mem_unipotent`: the
  composites. \(\Theta_L\) carries the points of the centralizer,
  respectively of the dynamic unipotent subgroup, of \(\lambda\) into the
  corresponding subgroups of \(\mathcal F_M(L)\) for
  `Dynamic.Affine.cocharacter χ`.

*Lie algebras.* Assume `[IsAffineHom G.X.hom]`.

- `modelPointEquiv_genericLieEquiv`: let \(X\) be a Lie kernel point of the
  model over \(K\). Send it to \(\mathrm{Lie}(G)\) by
  `M.genericLieEquiv` and view the result as a point of \(G\) over the dual
  numbers \(K[\varepsilon]\) (`GenericLie.equiv`). Its model point is the
  underlying point of \(X\). The proof unfolds `genericLieEquiv` as the
  inverse of `Lie.affineBaseChangeEquiv` followed by the generic
  isomorphism, and uses `Lie.affineBaseChangeEquiv_left`.
