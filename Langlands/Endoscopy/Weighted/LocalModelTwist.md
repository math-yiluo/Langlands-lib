# Twisting the split group and its torus by a torsor of pinned automorphisms

Let `D` be a based root datum, `k` a field, `f : X ⟶ Spec k` a scheme over `k`, and `ρ` an
étale right torsor over `X` under the group `basedAutomorphisms D.datum D.base` of automorphisms
of `D` preserving the base. The module twists the split pinned group of `D` over `k`, scalar
extended to `X`, and its split maximal torus by `ρ`, and descends the torus inclusion.

## Contents

- `commAut T` views an automorphism of a commutative group scheme `T` as an automorphism of
  its underlying group scheme.
- `torusAction D f` is the action of `basedAutomorphisms D.datum D.base` on the split torus
  `Tk k` of `D`, scalar extended along `f`: the action `splitOuterTorus D k` on characters,
  transported to the torus and base changed.
- `torusAction_square D f d`: the base-changed inclusion of the split torus into the split
  group intertwines `torusAction D f d` with the pinned action `relativePinnedAction D f d` on
  the group. This is the base change of `splitOuterAction_square`.
- `isCommMonObj_twist`: a twist of a commutative group scheme is commutative. Two points of
  the twist commute because, after pulling back to any framed test object, the chart identifies
  them with points of the commutative input.
- `exists_torusTwist D f ρ`: there is a twisted group `B` of the base-changed split torus by
  `ρ` along `torusAction D f`, and its structure morphism is affine. This is
  `TwistedGroup.exists_of_descent`, applied with the affine descent, map descent and group
  descent statements of the Library; the base-changed torus is affine over `X` because the
  split torus is diagonalizable, hence affine, and affineness is stable under base change.
- `twistedTorus B` is the twisted torus as a commutative group scheme over `X`.
- `exists_torusMap B H`: for a twisted torus `B` and a twisted group `H : PinnedForm D f ρ`,
  there is a homomorphism `j : B.bundle ⟶ H.bundle` that, in every frame `e` of `ρ`, is the
  base-changed split torus inclusion read through the charts of `B` and `H`. The underlying
  morphism comes from the map descent statement `twistMap`, which applies because of
  `torusAction_square`. It is a homomorphism because multiplicativity can be tested on framed
  test objects (`TwistedGroup.hom_ext_frames`), where the charts are multiplicative and the
  split inclusion is a homomorphism.
- `chartIso_comp_torusMap B H j hj e`: if `j` is characterized as in `exists_torusMap`, then
  for every frame `e` over `T`, the base change of `j` to `T` is the base change of the split
  torus inclusion, conjugated by the chart isomorphisms `B.chartIso e` and `H.chartIso e`.
  The two morphisms agree on all points; on points the chart isomorphisms are the charts in the
  restricted frames, so this is the characterization of `j` in those frames.
- `isTorus_twist B`: the twisted torus is a torus over `X` in the sense of
  `RelativeTorus.IsTorus`. Over each member of an étale cover on which `ρ` has a frame, the
  chart isomorphism identifies it with a base change of the split torus `Tk k`.
- `property_of_etaleCover`: a property of scheme morphisms that is local on the target and
  descends along surjective étale morphisms can be checked after base change to each member of
  an étale covering family; the coproduct of the members is a single surjective étale morphism.
- `isClosedSubgroup_of_etaleCover`: closedness of a homomorphism of group schemes can be
  checked after base change to each member of an étale covering family, because closed
  immersions descend along surjective étale morphisms.
- `isClosedSubgroup_torusMap B H j hj`: the descended torus inclusion is a closed subgroup.
  Over each member of an étale cover on which `ρ` has a frame it is, by
  `chartIso_comp_torusMap`, the base change of the closed split torus inclusion up to
  isomorphisms on both sides.
