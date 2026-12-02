# Maps between pullbacks, central pushouts and Baer sums of group extensions

A homomorphism of group extensions from \(1\to A\to E\to B\to 1\) to
\(1\to A'\to E'\to B'\to 1\) is a homomorphism \(f\colon E\to E'\) together
with homomorphisms \(\alpha\colon A\to A'\) and \(\beta\colon B\to B'\) such
that \(f\circ i=i'\circ\alpha\) and \(p'\circ f=\beta\circ p\). Fiber products,
pushouts of central extensions and Baer sums are functorial for such
homomorphisms. This module constructs the induced maps for the constructions
`Pullback` ([pullback of extensions](ExtensionPullback.md)), `CentralPushout`
([central pushout](ExtensionCentralPushout.md)) and `BaerSum`
([Baer sum](ExtensionBaerSum.md)).

The three maps follow from the fiber product and quotient constructions in
the modules linked above. They give the ingredients for the vertical map
from the local L-group extension to the global L-group extension in the
diagram of Gan and Gao, *The Langlands–Weissman program for
Brylinski–Deligne extensions*, Astérisque 398 (2018), §13.2, pp. 244–245.
The retained source is `gan-gao-2018-langlands-weissman-program` with SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.

## Fiber products

Let \(p\colon E\to B\), \(f\colon D\to B\), \(p'\colon E'\to B'\) and
\(f'\colon D'\to B'\) be homomorphisms, and let \(u\colon E\to E'\),
\(v\colon D\to D'\) and \(\beta\colon B\to B'\) satisfy
\(p'\circ u=\beta\circ p\) and \(f'\circ v=\beta\circ f\).

- `pullbackMap p f p' f' u v β hp hf` is the homomorphism
  \((e,d)\mapsto(u(e),v(d))\) from `Pullback p f` to `Pullback p' f'`. It is
  defined by `pullbackLift`; the two coordinates of its value are given by
  `pullbackMap_val`, `pullbackFst_pullbackMap` and `pullbackSnd_pullbackMap`.
- `pullbackMap_inl` applies when \(p,p'\) are the projections of extensions
  with inclusions \(i,i'\) and \(u\circ i=i'\circ\alpha\). The induced map
  sends the kernel point \((i(a),1)\) of the pullback extension along \(f\)
  to the kernel point \((i'(\alpha(a)),1)\) of the pullback extension along
  \(f'\). The projection of each extension is its second coordinate.
- `pullbackMap_mem_ker`: \(v\) carries the kernel of \(f\) into the kernel of
  \(f'\), because \(f'(v(d))=\beta(f(d))=1\).
- `pullbackMap_kerLift`: the map of fiber products carries the point
  \((1,d)\), \(d\in\operatorname{Ker}f\) (`pullbackKerLift`), to the point
  \((1,v(d))\).

## Central pushouts

Let `S` be a central extension \(1\to A\to E\to B\to 1\) and `j` a
homomorphism from \(A\) to the centre of a group \(D\); let `S'` and `j'` be
a second such pair, with groups \(A',E',B',D'\). Let \(f\colon E\to E'\) and
\(\alpha\colon A\to A'\) satisfy \(f\circ i=i'\circ\alpha\), and let
\(\gamma\colon D\to D'\) satisfy \(\gamma\circ j=j'\circ\alpha\).

- `centralPushoutMap S hS j S' hS' j' f α γ hf hγ` is the homomorphism
  `CentralPushout S hS j →* CentralPushout S' hS' j'` that sends the class of
  \((d,e)\) to the product of the image of \(\gamma(d)\) and the image of
  \(f(e)\) (`centralPushoutMap_quotient`). It is obtained from the universal
  property `centralPushoutLift`: the images of \(D'\) and \(E'\) in the target
  commute (`centralPushout_commute`), and the two composites from \(A\) agree
  by the two hypotheses and `centralPushout_agree`.
- `centralPushoutMap_inl` and `centralPushoutMap_fromOld`: the map is
  \(\gamma\) on the image of \(D\) and \(f\) on the image of \(E\).
- `centralPushoutMap_rightHom`: if \(f\) covers \(\beta\colon B\to B'\), then
  so does the map of central pushouts, for the projections of the extensions
  `centralPushoutExtension`.

## Baer sums

Let `S₁`, `S₂` be central extensions of \(B\) by \(A\) with middle groups
\(E_1\), \(E_2\).

- `baerSum_commute`: if \(E_1\) and \(E_2\) are commutative, any two points of
  the Baer sum commute. The fiber product of two commutative groups is
  commutative, and the Baer sum is a quotient of it.

Let `S₁'`, `S₂'` be central extensions of \(B'\) by \(A'\), and let
\(f_1\colon E_1\to E_1'\) and \(f_2\colon E_2\to E_2'\) be homomorphisms of
extensions with the same \(\alpha\colon A\to A'\) and the same
\(\beta\colon B\to B'\).

- `baerSumMap S₁ S₂ h₁ h₂ S₁' S₂' h₁' h₂' f₁ f₂ α β hinl₁ hinl₂ hright₁ hright₂`
  is the homomorphism of Baer sums sending the class of \((e_1,e_2)\) to the
  class of \((f_1(e_1),f_2(e_2))\) (`baerSumMap_quotient`). It is the map
  induced on quotients by `pullbackMap`; the anti-diagonal pair
  \((i_1(a),i_2(a)^{-1})\) is sent to the anti-diagonal pair
  \((i_1'(\alpha a),i_2'(\alpha a)^{-1})\), so the relation subgroup
  `baerSumRelation` is carried into the relation subgroup of the target.
- `baerSumMap_inl`: the map restricts to \(\alpha\) on the kernels.
- `baerSumMap_rightHom`: the map covers \(\beta\).
