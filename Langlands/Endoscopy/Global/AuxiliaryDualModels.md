# Dual models on an inner family and at the places

`Langlands.Endoscopy.Global.AuxiliaryDualModelsStatement` is an internal
statement about the matrix model in `Langlands.Stabilization.Elliptic.DualModel`.
It isolates the change of group needed to use a dual realization of a
quasi-split auxiliary group in its global K-family.

Let \(F\) be a number field, \(H\) a `GlobalKGroup F` and \(i\) an index
whose connected group \(H_i\) is quasi-split. Fix a Galois matrix L-group
\(L\) and a model \(M\) of the dual of \(H_i\) in \(L\). The two conclusions
are as follows.

* The same \(L\) supports a family of dual models for the groups \(H_j\)
  for all global indices \(j\). The value of this family at \(i\) is
  exactly \(M\), so its chosen embeddings of dual tori are retained.
* For every place \(v\), the pullback of \(L\) by the restriction map
  \(\Gamma_{F_v}\to\Gamma_F\) of `H.localization v` supports a dual model
  of the local component indexed by the image of \(i\).

The second assertion concerns one specified component at each place.
It imposes no separate equality of the local torus embeddings with
the global ones.

The motivation is the common dual group of inner forms and restriction
of the Galois action under extension of scalars. In the Library,
`Frame.inner` in `Langlands.Stabilization.Geometric.Frame` records that
the change of Galois actions on the global components is inner.
`ComponentLocalization.iso` in `Langlands.Stabilization.Geometric.LocalProduct`
identifies the local component with the scalar extension. Thus the two
comparisons correspond respectively to inner conjugacy and restriction
of the Galois action on root data. The statement asks for these comparisons
in the matrix formulation, including the `DualModel.compare` requirement
for the choices of maximal tori of each group. The local conclusion has
the form of the restriction used for `Realization.localDualModel` in
`Langlands.Endoscopy.Global.Setting`. This module states the result without
proving it.
