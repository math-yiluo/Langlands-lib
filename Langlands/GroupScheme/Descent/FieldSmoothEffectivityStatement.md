# Effective descent of smooth group schemes along field extensions

The module `Langlands.GroupScheme.Descent.FieldSmoothEffectivityStatement` states the group
scheme case, over fields, of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5
Theorem 1, printed p. 157 (literature ID `bosch-lutkebohmert-raynaud-1990-neron-models`, file
SHA-256 `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`; printed page `p`
is PDF page `p + 7`). The module states a proposition and proves nothing.

## The proposition

`Langlands.GroupScheme.Descent.FieldSmoothGroupSchemeDescentStatement.{u}` quantifies over

- types `K K' : Type u` which are fields, with an algebra structure `Algebra K K'`, that is,
  a field extension `K → K'`;
- a group scheme `G : GroupScheme (Spec K')` (the Library's `Grp (Over (Spec K'))`, with its
  actual multiplication, unit and inverse) whose structure morphism `G.X.hom` is smooth,
  separated, locally of finite type and quasi-compact, that is, `G` is smooth, separated and
  of finite type over `K'`;
- an actual Čech descent datum `D : Datum p G` along
  `p := Spec.map (CommRingCat.ofHom (algebraMap K K')) : Spec K' ⟶ Spec K`
  (module `Langlands.GroupScheme.Descent.Data`).

It asserts that there are a solution `s : Solution D` and the four properties `Smooth`,
`IsSeparated`, `LocallyOfFiniteType` and `QuasiCompact` of the structure morphism
`s.obj.X.hom` of the descended group scheme `s.obj : GroupScheme (Spec K)`.

By the definitions of `Langlands.GroupScheme.Descent.Data`:

- `D.overlap` is an isomorphism of group schemes over `Spec K' ×_{Spec K} Spec K'` from the
  pullback of `G` along the first projection to its pullback along the second projection,
  and `D.cocycle` is the cocycle condition on the triple overlap: the pullback along `p12`
  followed by the pullback along `p23` equals the pullback along `p13`.
- A solution `s` consists of a group scheme `s.obj` over `Spec K`, an isomorphism of group
  schemes `s.iso` from the base change of `s.obj` along `p` to `G`, and the compatibility of
  `s.iso` with the canonical datum of the base change and with `D`.

The proposition has the same shape as
`Langlands.GroupScheme.Descent.DvrSmoothGroupSchemeDescentStatement` (module
`Langlands.GroupScheme.Descent.DvrSmoothEffectivityStatement`), with the faithfully flat
extension of discrete valuation rings replaced by an arbitrary field extension. A field
extension is faithfully flat, so no flatness hypothesis is needed.

## Correspondence with the source

BLR 6.5/1: let `R → R'` be a faithfully flat extension of discrete valuation rings (resp. of
fields), let `G'` be an `R'`-group scheme which is smooth, separated and of finite type over
`R'`, and let `X'` be an `R'`-torsor under `G'`; assume there are descent data with respect
to `R → R'` on `G'` and `X'` compatible with the group structure of `G'` and with the action
of `G'` on `X'`. Then `G'` descends to an `R`-group scheme `G` and `X'` to an `R`-torsor `X`
under `G`; by the properties of descent, `G` and `X` are smooth, separated and of finite type
over `R`.

- Only the group scheme and the case of fields ("resp. of fields") are stated: the torsor `X'`
  of the source is omitted. BLR remark (printed pp. 159–160) that the group is handled as the
  trivial torsor under itself.
- BLR §6.1, printed pp. 131–132, introduce descent data and their effectivity for
  quasi-coherent modules: a covering datum `φ : p₁*F' → p₂*F'` satisfying the cocycle
  condition `p₁₃*φ = p₂₃*φ ∘ p₁₂*φ`. On printed p. 135 they adapt these definitions to
  schemes: a descent datum on an `S'`-scheme `X'` is an `S''`-isomorphism `p₁*X' → p₂*X'`,
  with `S'' = S' ×_S S'`, which satisfies the cocycle condition. BLR §6.5, printed p. 156,
  require of a descent datum on a group scheme `G'` that it be compatible with the group
  multiplication, that is, that `φ` be an isomorphism of group schemes over `S''`. The
  Library's `Datum` is exactly such an isomorphism of group schemes with this cocycle
  condition, written in diagrammatic order.
- The descent of `G'` to `G` with its group structure (the effectivity of the datum, BLR
  §6.1, printed pp. 132 and 135) is recorded by `Solution D`: a `K`-group scheme with an
  isomorphism of group schemes from its base change to `G'` which carries the canonical
  datum to `D`.
- "Of finite type" is expressed as locally of finite type and quasi-compact, for the given
  group scheme and for the descended one. The four properties of the descended group are
  part of BLR's assertion.
- Both fields, and hence both spectra, are in the same universe `u`.

BLR prove the case of fields on printed p. 160, as the first step of the proof of 6.5/1: a
limit argument replaces `K'` by a `K`-subalgebra `C` of finite type; for a maximal ideal `m`
of `C` the residue field `C/m` is finite over `K`. If `[C/m : K] = 1`, the morphism
`Spec C → Spec K` has a section and the descent with respect to it is effective (BLR §6.1
Lemma 5, printed p. 135); if `[C/m : K] > 1`, the same argument applied to
`Spec(C ⊗_K C/m) → Spec C/m` allows `K'` to be replaced by `C/m`. For finite `K'/K`, the
descent is trivial for radicial extensions, and for Galois extensions it is a Galois descent
(BLR §6.2 Example B, printed p. 139), effective because finitely many points lie in an
affine open subscheme (by quasi-projectivity, BLR §6.4 Theorem 1, printed p. 153, or by
translation arguments).

## Use

In the proof of the case of discrete valuation rings (printed pp. 160–162), BLR first descend
the generic fibre: for an extension `R → R'` of discrete valuation rings with fraction fields
`K → K'`, the base change of a descent datum on `G'` to the generic fibres is a descent datum
on `G'_{K'}` along `K → K'`, which is the situation of this proposition. This module states
the proposition only and constructs no such base change.
