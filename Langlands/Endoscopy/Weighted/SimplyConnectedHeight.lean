import Langlands.Endoscopy.Weighted.TwistedHeight
import Langlands.Endoscopy.Weighted.SimplyConnectedTransport

/-! # Iwasawa heights of a Levi component and of its simply connected cover

Heights of the simply connected cover `L_sc` and heights of `L`, matched through the
morphism `L_sc → L`, satisfy the compatibility of `IsCoverComparison.projectedWeight_eq`.
Hence the weight of `π(l)` for `L` equals the weight of `l` for `L_sc`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily

universe u v v' w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Local heights are natural: the height of `h` evaluated on the restriction of a character
`χ` along `f` is the height of `f(h)` evaluated on `χ`. -/
theorem localHeight_characterRestrict {H M : GroupScheme (Spec (CommRingCat.of F))}
    (f : H ⟶ M) (h : rationalPoints H) (χ : rationalCharacters M) :
    (localHeight H h).toAdd (characterRestrict f χ) =
      (localHeight M (rationalPoints.map f h)).toAdd χ := by
  apply Real.exp_injective
  rw [exp_localHeight, exp_localHeight, rationalCharacterEval_characterRestrict]

local instance coverHeightTopology (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F G.X

variable {G M S : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffine M.X.left] [IsAffine S.X.left]
  {X : Type v} {Y : Type v'} {E' E : Type w} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Heights of a simply connected cover matched with the heights `HL` of `L`.

`HL` gives the heights of `L(F)` (rational points of `G`) for the chambers of the root set `R`
in the Levi space `a`, with Levi `M`. The field `sc` gives the heights of `L_sc(F)` (rational
points of `S`) for `Rs` in `as`, with Levi `MS`. The morphisms `π : S ⟶ G` and `πM : MS ⟶ M`
carry the hyperspecial subgroup, the Levi and the unipotent radical of each chamber of `as`
into those of the corresponding chamber of `a`. The isometry `iso` is a cover comparison and is
the map induced by `πM` on the spaces of the Levi components (`project`). -/
structure CoverHeightData {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {R : Finset E} {a : Submodule ℝ E} (HL : TwistedHeightData B U M R a)
    (Bs : TwistedSpace (rationalPoints S) Y) (Us : TwistedUnit Bs)
    (MS : GroupScheme (Spec (CommRingCat.of F))) [IsAffine MS.X.left]
    (Rs : Finset E') (as : Submodule ℝ E') where
  /-- The heights of the cover. -/
  sc : TwistedHeightData Bs Us MS Rs as
  /-- The isometry of Euclidean spaces. -/
  iso : E' →ₗᵢ[ℝ] E
  /-- `iso` matches the roots and Levi spaces of the cover with those of `L`. -/
  comparison : IsCoverComparison iso Rs as R a
  /-- The morphism from the cover. -/
  π : S ⟶ G
  /-- Its restriction to the Levi components. -/
  πM : MS ⟶ M
  /-- `π` maps the hyperspecial subgroup of the cover into that of `L`. -/
  level : ∀ k ∈ Us.K, rationalPoints.map π k ∈ U.K
  /-- `π` restricts to `πM` on the Levi components. -/
  embed : ∀ m, rationalPoints.map π (sc.embedM m) = HL.embedM (rationalPoints.map πM m)
  /-- `π` maps the unipotent radical of the chamber of a regular `x` into that of `iso x`. -/
  unipotent : ∀ x, IsRegular Rs as x → ∀ u ∈ sc.N (posSet Rs x),
    rationalPoints.map π u ∈ HL.N (posSet R (iso x))
  /-- `iso` is the map induced by `πM` on the spaces of the Levi components. -/
  project : ∀ h : rationalCharacters MS →+ ℝ,
    iso (sc.project h : E') = (HL.project (h.comp (characterRestrict πM)) : E)

namespace CoverHeightData

variable {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {R : Finset E}
  {a : Submodule ℝ E} {HL : TwistedHeightData B U M R a}
  {Bs : TwistedSpace (rationalPoints S) Y} {Us : TwistedUnit Bs}
  {MS : GroupScheme (Spec (CommRingCat.of F))} [IsAffine MS.X.left]
  {Rs : Finset E'} {as : Submodule ℝ E'} (C : CoverHeightData HL Bs Us MS Rs as)

omit [IsAffine M.X.left] in
/-- The Levi height of `m ∈ M_sc(F)` maps under `iso` to the Levi height of `π(m)`. -/
theorem leviHeight_map (m : rationalPoints MS) :
    C.iso (C.sc.leviHeight m : E') = (HL.leviHeight (rationalPoints.map C.πM m) : E) := by
  rw [TwistedHeightData.leviHeight, TwistedHeightData.leviHeight, C.project]
  rw [show (localHeight MS m).toAdd.comp (characterRestrict C.πM) =
      (localHeight M (rationalPoints.map C.πM m)).toAdd from
    AddMonoidHom.ext fun χ => localHeight_characterRestrict C.πM m χ]

/-- The height of `l ∈ L_sc(F)` at a chamber of `as` maps under `iso` to the height of `π(l)`
at the corresponding chamber of `a`. -/
theorem height_map (ha : IsLeviSpace R a) (l : rationalPoints S) {x : E'}
    (hx : IsRegular Rs as x) :
    C.iso (C.sc.height l (posSet Rs x) : E') =
      (HL.height (rationalPoints.map C.π l) (posSet R (C.iso x)) : E) := by
  have hS : posSet Rs x ∈ parabolics Rs as := mem_parabolics_iff.mpr ⟨x, hx, rfl⟩
  have hP : posSet R (C.iso x) ∈ parabolics R a :=
    mem_parabolics_iff.mpr ⟨C.iso x, C.comparison.isRegular_map ha hx, rfl⟩
  obtain ⟨m, u, hu, k, hk, rfl⟩ := C.sc.factor _ hS l
  rw [C.sc.height_eq hS hu m hk, map_mul, map_mul, C.embed,
    HL.height_eq hP (C.unipotent x hx u hu) _ (C.level k hk), C.leviHeight_map]

/-- The heights satisfy the compatibility used in `IsCoverComparison.projectedWeight_eq`. -/
theorem height_map_starProjection (ha : IsLeviSpace R a) (l : rationalPoints S) :
    ∀ x, IsRegular Rs as x → C.iso (C.sc.height l (posSet Rs x) : E') =
      (centralSpace R)ᗮ.starProjection
        (HL.height (rationalPoints.map C.π l) (posSet R (C.iso x)) : E) := by
  intro x hx
  rw [← C.height_map ha l hx,
    Submodule.starProjection_eq_self_iff.mpr (C.comparison.map_mem_orthogonal _)]

/-- **Waldspurger, §4.3, p. 147.** Under `WeightHullStatement`, for `l ∈ L_sc(F)` the weight
of `π(l)` for `L` equals the weight of `l` for `L_sc`: `v^L_R(π l) = v^{L_sc}_{R_sc}(l)`. -/
theorem twistedWeight_map (hW : WeightHullStatement.{w}) (hR : IsRootSet R)
    (ha : IsLeviSpace R a) (l : rationalPoints S)
    (hpos : IsPositiveOrthogonalSet R a (-HL.height (rationalPoints.map C.π l))) :
    twistedWeight R a (HL.height (rationalPoints.map C.π l)) =
      twistedWeight Rs as (C.sc.height l) :=
  C.comparison.twistedWeight_eq' hW hR ha hpos (C.height_map_starProjection ha l)

end CoverHeightData

end Langlands.Endoscopy.Weighted
