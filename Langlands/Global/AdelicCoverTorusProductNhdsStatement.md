# Products of the simply connected cover and a maximal torus near `1` in `G(𝔸)`

`Langlands.Global.AdelicCoverTorusProductNhdsStatement` is the following assertion.
Let `F` be a number field and let `G`, `D`, `C` be group schemes over `Spec F` and `T` a
commutative group scheme over `Spec F`, with morphisms `d : D ⟶ G`, `π : C ⟶ D` and
`t : T ⟶ G` such that

- `IsSimplyConnectedDerivedCover d π`: `G` is connected reductive, `d` is the inclusion of
  its derived group, and `π` is the simply connected central cover of `D`;
- `IsMaximalTorus t`: `t` is a maximal torus of `G`.

Then the set

  `{ (π ≫ d)(X) · t(s) : X ∈ C(𝔸_F), s ∈ T(𝔸_F) }`

belongs to the neighbourhood filter `𝓝 1` of the identity in `G(𝔸_F)`, that is, it contains
an open neighbourhood of `1`.

## The Lean formulation

- `AdelicGroupPoints F H` is the group of points of `H` with values in the adele ring
  `AdeleRing (𝓞 F) F`, viewed as the `F`-algebra `CommAlgCat.of F (AdeleRing (𝓞 F) F)`. Its
  topology is the instance `AdelicGroupPoints.topologicalSpace` of the module
  `Langlands.Global.AdelicGroupPointTopology`: the topology `affinePointsTopologicalSpace`,
  the coarsest one for which evaluation of global functions is continuous.
- The maps on adelic points are `GroupScheme.affinePointsTarget` of `π ≫ d` and of `t`,
  evaluated at that algebra. Products are taken in the group `AdelicGroupPoints F G`.
- The statement quantifies over all such data in a universe `u`. It has exactly the two
  hypotheses above and no instance hypotheses on `G`; connected reductivity of `G` is part
  of `IsSimplyConnectedDerivedCover d π`. The hypotheses are those recorded by the fields
  `dG`, `πG`, `t`, `coverG` and `maxT` of
  `Langlands.Stabilization.TwistedElliptic.TorusResolution`, to which the statement applies
  directly.
- Only a neighbourhood of `1` is asserted. The argument below shows that the set is an open
  subgroup; the Lean statement does not say so.

For an affine scheme of finite type over `F`, Conrad (Prop. 2.1, p.2) characterises this
topology on adelic points as the weakest one making the coordinate functions continuous,
and Thm. 3.6 (p.6) identifies it with the restricted product of the local groups `G(F_v)`
with respect to `G(𝒪_v)` for an integral model. The statement uses neither
identification.

## Mathematical source

No single source states the result in this form. It is derived from two classical
results.

1. **Lifting the action of the torus.** By Borel–Tits, Prop. 2.24(i), the action of `G` on
   itself by conjugation lifts uniquely to an action on the simply connected cover `C` of
   the derived group, compatible with `π ≫ d`. Restricting this action to `T` gives the
   semidirect product `C ⋊ T` and a homomorphism of algebraic groups

     `m : C ⋊ T → G`, `(x, s) ↦ (π ≫ d)(x) · t(s)`.

   The map `m` is surjective, because `G = D · Z(G)°` and the central torus `Z(G)°` lies
   in `T`. Its kernel `{ (x, s) : (π ≫ d)(x) = t(s)⁻¹ }` is isomorphic, through
   `(x, s) ↦ x`, to the preimage `T_C` of `T` in `C`. That preimage is the inverse image of
   the maximal torus `T ∩ D` of `D` under the central isogeny `π`, so it is a maximal torus
   of `C`, and in particular connected. Hence
   `1 → T_C → C ⋊ T → G → 1` is an exact sequence of connected linear algebraic groups
   over `F`.

2. **Open image on adelic points.** For an exact sequence `1 → G' → G̃ → G'' → 1` of
   connected linear algebraic groups over a number field, the image of `G̃(𝔸)` in `G''(𝔸)`
   is open (Ono, Prop. 1.2.1). Sansuc, Lemme 10.3(i), states that it is an open subgroup.
   The local maps `G̃(F_v) → G''(F_v)` are open, and `G̃(𝒪_v) → G''(𝒪_v)` is surjective
   for almost all `v` because the connected kernel has trivial Galois cohomology over
   finite fields (Lang, Cor. to Thm. 1 and Thm. 2) and so over `𝒪_v`.

As a set, `(C ⋊ T)(𝔸_F)` is `C(𝔸_F) × T(𝔸_F)`, and `m` sends `(X, s)` to
`(π ≫ d)(X) · t(s)`. Its image is therefore exactly the set in the statement, and step 2
applied to the sequence of step 1 shows that this set is open and contains `1`.

The torus cannot be replaced by the central torus alone. The multiplication map
`C × Z(G)° → G` is surjective with finite kernel, and the image of the adelic points of
such an isogeny is generally not open. For `G = GL₂` the image of
`SL₂(𝔸_F) × 𝔾ₘ(𝔸_F)` is the set of adelic matrices whose determinant is a square in
`𝔸_F^×`. That set contains no neighbourhood of `1`, because `𝒪_v^×` is not contained in
the squares for any odd finite place `v`.

## Sources

- A. Borel and J. Tits, *Compléments à l'article « Groupes réductifs »*, Publ. Math.
  IHÉS 41 (1972), Prop. 2.24(i), printed p.262. Registered source
  `borel-tits-1972-complements-groupes-reductifs`, SHA-256
  `7639a6a59bdb4520ca171fa61c192c000f00396460b05b32766d56dee5a84e49`.
- T. Ono, *On the relative theory of Tamagawa numbers*, Ann. of Math. 82 (1965),
  Prop. 1.2.1, printed pp.92–93. Registered source `ono-1965-relative-tamagawa-numbers`,
  SHA-256 `a2f48debfbd00531cbdbfe9b4242338154969e05de75e1834d9c4f55292e25ef`.
- J.-J. Sansuc, *Groupe de Brauer et arithmétique des groupes algébriques linéaires sur un
  corps de nombres*, J. reine angew. Math. 327 (1981), Lemme 10.3(i), printed p.74.
  Registered source `sansuc-1981-groupe-de-brauer`, SHA-256
  `6ab8ab81996eeec37552a285700eef84d5e418e05975f9192412f1223341b02f`.
- B. Conrad, *Weil and Grothendieck approaches to adelic points* (2011), Prop. 2.1 (p.2)
  and Thm. 3.6 (p.6). Registered source `conrad-2011-weil-grothendieck-adelic-points`,
  SHA-256 `fe4a9193aff4ef575665b40971f3da32f850a74d87b3f2d0fa28bba26b9cbabb`.
- S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), Cor. to Thm. 1
  (p.557) and Thm. 2 (pp.557–558). Registered source
  `lang-1956-algebraic-groups-over-finite-fields`, SHA-256
  `665286caefaa894cf789f3b4ce3027accdf4d583836e8b13aafeab744373b44d`.
