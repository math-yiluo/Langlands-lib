# Étale descent of rational homomorphisms over a connected base: proof

`Langlands.AbelianScheme.connectedEtaleRationalHomDescent` proves
`Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentStatement.{u}` from
the module `Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentStatement`:

```lean
theorem connectedEtaleRationalHomDescent : ConnectedEtaleRationalHomDescentStatement.{u}
```

So: let `S` be a connected locally noetherian scheme on which every positive
integer is a unit, and let `g k : W k ⟶ S` be étale morphisms from connected
locally noetherian schemes whose images cover `S`. Let `A` and `B` be abelian
schemes over `S`, and let `e k` be rational homomorphisms between their
pullbacks to the `W k`. If these agree under `baseChangeSquareIso` on every
connected locally noetherian common test, then some `f : Hom0 A B` satisfies
`rationalBaseChangeHom (g k) f = e k` for every `k`.

The proof uses exactly the hypotheses of the statement. It follows the
denominator argument described in the statement's Markdown: find one
denominator that works on every member, descend the resulting actual
homomorphisms, and divide.

## Dependencies

The module imports the statement module and

- `Langlands.AbelianScheme.Tate.IntegralReflectionAlgebra`, for
  `Tate.exists_positive_integral_multiple` (every rational homomorphism has a
  positive integral multiple that is actual) and `Tate.ofHom_injective` (when
  every positive integer is a unit on the base, `Rationalization.ofHom` is
  injective on actual homomorphisms);
- `Langlands.AbelianScheme.Tate.ConnectedTorsionDetection`, for
  `Tate.kernel_comp_eq_one_of_levelMap_eq_zero`: over a connected locally
  noetherian base on which `n` is a unit, an actual homomorphism that kills
  the level-`n` points at one geometric point kills the scheme kernel of
  multiplication by `n`;
- `Langlands.AbelianScheme.Tate.IntegralBaseChange`, for
  `GroupScheme.Tate.levelBaseChange`, the identification of level-`n` points
  of a pullback with level-`n` points of the original group;
- `Langlands.AbelianScheme.TorsionFiniteEtale`, for `torsionFiniteEtale`
  (`n`-torsion is finite étale when `n` is a unit), the input that
  `kernel_comp_eq_one_of_levelMap_eq_zero` takes;
- `Langlands.GroupScheme.Descent.EtaleCoverHomDescent`, which descends
  actual group-scheme homomorphisms along a small étale covering family:
  `EtaleCoverHomDescent.Compatible`, `EtaleCoverHomDescent.hom` and
  `EtaleCoverHomDescent.baseChange_hom`. That module shows that a small
  étale covering family is effective epimorphic in schemes
  (`EtaleCoverHomDescent.effectiveFamily`);
- `Langlands.AlgebraicGeometry.LocallyNoetherianConnectedComponentOpenProof`,
  for `locallyNoetherianConnectedComponentOpen_proof`: connected components
  of a locally noetherian scheme are open;
- `Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure`, for geometric points.

Through these imports it also uses `multiplication_isIsogeny_of_isUnit`
(multiplication by a unit `n` is an isogeny), the factorization
`GroupScheme.IsogenyFactorization.lift` and `.fac` through an isogeny of a
homomorphism killing its kernel, `Tate.groupHom_nsmul_id`
(`groupHom (n • 𝟙 B)` is multiplication by `n`), and
`GroupScheme.baseChangeCompIso_inv_fst`. From Mathlib it uses
`Scheme.Pullback.exists_preimage_pullback`, `Scheme.hom_ext_of_forall`,
`morphismRestrict_ι`, `Scheme.Cover.mkOfCovers`, openness of étale maps and
`IsClopen.eq_univ`.

The auxiliary results are in the namespace
`Langlands.AbelianScheme.ConnectedEtaleRationalHomDescent`.

## Small auxiliary results

- `isUnit_index_of_hom`: if every positive integer is a unit in `Γ(Y, ⊤)`,
  the same holds in `Γ(X, ⊤)` for any morphism `X ⟶ Y`.
- `levelMap_comp` and `levelMap_multiplication`: on level-`n` points the
  action of a composite is the composite action, and multiplication by `n`
  acts by zero.
- `smul_comp0`, `comp0_smul`: `comp0` is `ℚ`-linear in each argument.
- `eq_comp0_of_square`: from a commuting square
  `comp0 r (homToHom0 iY.hom) = comp0 (homToHom0 iX.hom) r'` with
  isomorphisms `iX`, `iY`, it solves
  `r' = comp0 (homToHom0 iX.inv) (comp0 r (homToHom0 iY.hom))`.
- `rationalBaseChangeHom_homToHom0`: `rationalBaseChangeHom` sends
  `homToHom0 f` to `homToHom0 ((baseChange b).map f)`.

## Integrality is detected after pullback to a nonempty scheme

`exists_homToHom0_of_baseChange` is the one-point integrality criterion. Let
`W` be connected and locally noetherian with every positive integer a unit,
let `b : Z ⟶ W` with a point `z : Z`, and let `r : Hom0 A B` be such that
`rationalBaseChangeHom b r = homToHom0 χ` for an actual `χ` over `Z`. Then
`r = homToHom0 g` for an actual `g : A ⟶ B`.

The proof writes `homToHom0 f = n • r` with `n > 0`
(`Tate.exists_positive_integral_multiple`). Pulling back and using
`Tate.ofHom_injective` over `Z` gives `(baseChange b).map f = n • χ`, so the
pullback of `f` is multiplication by `n` followed by `χ`. Let `Ω` be an
algebraic closure of the residue field of `z` and `t : Spec Ω ⟶ Z` the
resulting geometric point. Every level-`n` point of `A` over `t ≫ b` comes,
through `levelBaseChange`, from a level-`n` point of the pullback over `t`.
On such a point the pullback of `f` acts as `χ` after multiplication by `n`,
which is zero. Hence `f` kills all level-`n` points at the geometric point
`t ≫ b` of `W`, and `Tate.kernel_comp_eq_one_of_levelMap_eq_zero` shows that
`f` kills the kernel of multiplication by `n` on `A`. Since that
multiplication is an isogeny (`multiplication_isIsogeny_of_isUnit`),
`IsogenyFactorization.lift` gives `g` with `(n • 𝟙 A) ≫ g = f`, so
`n • g = f`. Then `n • homToHom0 g = n • r`, and dividing by `n` in the
`ℚ`-vector space `Hom0 A B` gives `homToHom0 g = r`.

## The comparison isomorphism on points

The section `Square` computes `baseChangeSquareIso g g' a a' h A` on
underlying schemes.

- `hom_baseChangeCompIso_inv_fst` and `hom_baseChangeCompIso_hom_fst` say
  that `baseChangeCompIso` commutes with the projections to `A.X.left`.
  `hom_eqToHom_fst` says the same for the transport `eqToHom`.
- `hom_baseChangeSquareIso_fst` combines them: after `baseChangeSquareIso`,
  the two-step projection through `W'` equals the two-step projection
  through `W`. `hom_baseChangeSquareIso_snd` says that the isomorphism lies
  over the common test scheme.
- `hom_baseChange_map_fst`: the pullback of an actual homomorphism `ψ`
  commutes with the first projection.

`square_point_eq` is the pointwise consequence. Let `φ` and `φ'` be actual
homomorphisms over `W` and `W'` with
`(baseChange a).map φ ≫ (baseChangeSquareIso … B).hom =
(baseChangeSquareIso … A).hom ≫ (baseChange a').map φ'`. Let
`x : Z ⟶ pullback A.X.hom g` and `y : Z ⟶ pullback A.X.hom g'` lie over
`c ≫ a` and `c ≫ a'` for some `c : Z ⟶ V`, and have the same image in
`A.X.left`. Then `x ≫ hom φ ≫ pullback.fst B.X.hom g` equals
`y ≫ hom φ' ≫ pullback.fst B.X.hom g'`. The proof lifts `x` and `y` to points
`σ` and `σ'` of the two iterated pullbacks over `c`. It shows
`σ ≫ (baseChangeSquareIso … A).hom = σ'` with `pullback.hom_ext` and the
projection identities, and then evaluates the square identity at `σ`.

## Propagation of a denominator across overlapping members

`exists_homToHom0_of_meet` treats two members `g₁ : W₁ ⟶ S` and
`g₂ : W₂ ⟶ S`, with `W₁` and `W₂` locally noetherian, `W₂` connected and
`g₂` locally of finite type, and rational homomorphisms `e₁` and `e₂`
satisfying the statement's compatibility on all connected locally noetherian
common tests. If `c • e₁ = homToHom0 φ₁` for an actual `φ₁`, and some points
`y₁ : W₁` and `y₂ : W₂` have the same image in `S`, then `c • e₂` is actual
too.

The proof takes a point `p` of `pullback g₁ g₂` over `y₁` and `y₂`
(`Scheme.Pullback.exists_preimage_pullback`). It lets `V` be the connected
component of `p`. The fibre product is locally noetherian, so `V` is open
(`locallyNoetherianConnectedComponentOpen_proof`), and `V` is a connected
locally noetherian common test with the two projections `a` and `b`. The
compatibility on `V` and `eq_comp0_of_square` express
`rationalBaseChangeHom b (c • e₂)` as the image of `c • e₁` under
`baseChangeSquareIso`. That image is
`homToHom0 (iA.inv ≫ (baseChange a).map φ₁ ≫ iB.hom)`, where `iA` and `iB`
are the comparison isomorphisms for `A` and `B`. Since `V` contains `p`,
`exists_homToHom0_of_baseChange` over `W₂` shows that `c • e₂` is actual.

## Agreement of actual homomorphisms on the full overlap

`point_eq_of_square` turns the actual square identity on connected tests
into the compatibility condition of `EtaleCoverHomDescent`. Let `φ₁` and
`φ₂` be actual homomorphisms over `W₁` and `W₂`, where `W₁` is locally
noetherian and `g₂` is locally of finite type. Suppose they satisfy
`(baseChange a).map φ₁ ≫ (baseChangeSquareIso … B).hom =
(baseChangeSquareIso … A).hom ≫ (baseChange b).map φ₂` for every connected
locally noetherian common test. Then they take equal values in `B.X.left` on
any two points `x` and `y` of the pullbacks of `A` with equal image in
`A.X.left`.

The points `x` and `y` give `c : Z ⟶ pullback g₁ g₂`. The equality is proved
locally on `Z` with `Scheme.hom_ext_of_forall`. For `z : Z`, let `V` be the
connected component of `c z` in the fibre product, which is open. On the
open set `c ⁻¹ᵁ V`, the map `c` factors through `V` as `c ∣_ V`
(`morphismRestrict_ι`). Then `square_point_eq` applies with the test `V`,
its two projections and the hypothesis on `V`.

## Assembly

In `connectedEtaleRationalHomDescent`, every `g k` is locally of finite type,
since it is étale. `S` is nonempty because it is connected. Some member
`k₀` meets a chosen point of `S`, and
`Tate.exists_positive_integral_multiple (e k₀)` gives `N > 0` and an actual
`φ₀` with `homToHom0 φ₀ = (N : ℚ) • e k₀`.

Call a member `k` good if `(N : ℚ) • e k` is actual. By
`exists_homToHom0_of_meet`, applied with the statement's compatibility, a
member whose image meets the image of a good member is good. Let `U ⊆ S` be
the union of the images of the good members.

- `U` is open, since étale morphisms are open maps.
- The complement of `U` is open. A point `x ∉ U` is `g l y` for some `l`. If
  the open image of `g l` met `U`, then `l` would be good and `x` would lie
  in `U`.
- `U` contains the image of `k₀`, so `U = Set.univ` because `S` is connected
  (`IsClopen.eq_univ`).

Each `W l` is nonempty, being connected, so the image of `W l` meets `U` and
every member is good. Choose actual `φ l` with
`homToHom0 (φ l) = (N : ℚ) • e l`.

For every connected locally noetherian common test `Z` with `a ≫ g k = b ≫ g l`,
the actual identity
`(baseChange a).map (φ k) ≫ (baseChangeSquareIso … B).hom =
(baseChangeSquareIso … A).hom ≫ (baseChange b).map (φ l)` holds. It is
checked after `homToHom0`, which is injective by `Tate.ofHom_injective`
because the positive integers are units on `Z`. There it is `N` times the
statement's compatibility, by `rationalBaseChangeHom_homToHom0`,
`comp0_homToHom0` and the linearity of `rationalBaseChangeHom` and `comp0`.

The family `g` is a cover `𝒰` for the étale precoverage
(`Scheme.Cover.mkOfCovers K W g hcov hg`). The group homomorphisms
`groupHom (φ k)` are compatible in the sense of
`EtaleCoverHomDescent.Compatible`, by `point_eq_of_square`. So
`EtaleCoverHomDescent.hom` gives an actual `F : A ⟶ B` with
`(baseChange (g k)).map F = φ k` for every `k`
(`EtaleCoverHomDescent.baseChange_hom`). The witness is
`f := (N : ℚ)⁻¹ • homToHom0 F`. Then
`rationalBaseChangeHom (g k) f = (N : ℚ)⁻¹ • (N : ℚ) • e k = e k`.

## Provenance

The proof is internal to the Library and follows the derived argument
recorded in the statement's Markdown. There the connectedness argument is
traced to the rigidity lemma of Mumford, Fogarty and Kirwan, *Geometric
Invariant Theory*, third enlarged edition (1994), Chapter 6, §1,
Proposition 6.1. Integrality at one geometric point is tested with the
finite étale torsion, as in that argument, through
`Tate.kernel_comp_eq_one_of_levelMap_eq_zero`. One detail of the
implementation differs from the statement's Markdown. The actual numerators
are descended with the Library's `EtaleCoverHomDescent`, not by applying
Mathlib's fpqc sheaf condition directly. Its compatibility condition, on all
points of the full overlap, is derived from the statement's compatibility on
connected tests by covering the fibre product with its open connected
components.
