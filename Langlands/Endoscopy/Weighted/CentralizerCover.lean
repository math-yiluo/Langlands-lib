import Langlands.Endoscopy.Weighted.CentralizerPositivity
import Langlands.Endoscopy.Weighted.SimplyConnectedHeight
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.Endoscopy.Weighted.WeightProjectionProof
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # The simply connected cover in the descent of weights

The simply connected cover `D_SC` of the derived group of the connected centralizer `D`, the
preimages `L_sc` and `R_sc` of the Levi subgroups `L_Q` and `R` (Waldspurger 2009, §1.3 and
§4.4), heights on `L_sc` compared with the heights on `L_Q`, and the weight formula of §4.4,
`v_M̃(x) = Σ_L d^G̃_R(M̃, L) v^{L_sc}_{R_sc}(l)`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v v' w w'

attribute [local instance] twistedHeightTopology

section Comparison

variable {E' E : Type w'} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `e` embeds `E'` isometrically into `E`, carries the root set `Rs` onto `R`, identifies the
Levi space `as` with the preimage of `a`, and its range contains the span of `R`. This is the
comparison of the roots and spaces of a Levi subgroup `L_sc` of a simply connected group with
those of its image `L`: unlike `IsCoverComparison`, the range of `e` may contain central
directions of `L`. -/
structure IsLeviCoverComparison (e : E' →ₗᵢ[ℝ] E) (Rs : Finset E') (as : Submodule ℝ E')
    (R : Finset E) (a : Submodule ℝ E) : Prop where
  range : (centralSpace R)ᗮ ≤ LinearMap.range e.toLinearMap
  roots : e '' (Rs : Set E') = R
  levi : as = a.comap e.toLinearMap

/-- A cover comparison is a Levi cover comparison. -/
theorem IsCoverComparison.isLeviCoverComparison {e : E' →ₗᵢ[ℝ] E} {Rs : Finset E'}
    {as : Submodule ℝ E'} {R : Finset E} {a : Submodule ℝ E}
    (hc : IsCoverComparison e Rs as R a) : IsLeviCoverComparison e Rs as R a :=
  ⟨hc.range.ge, hc.roots, hc.levi⟩

end Comparison

section Heights

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M S : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine S.X.left] {X : Type v} {Y : Type v'}
  {E' E : Type w'} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Heights of a Levi subgroup `L_sc` of a simply connected group, matched with the heights
`HL` of its image `L`. The fields are those of `CoverHeightData`, with the comparison
`IsLeviCoverComparison` in place of `IsCoverComparison`: `π : S ⟶ G` and `πM : MS ⟶ M` carry the
hyperspecial subgroup, the Levi component and the unipotent radical of each chamber of `as` into
those of the corresponding chamber of `a`, and `iso` is the map induced by `πM` on the spaces of
the Levi components. -/
structure LeviCoverHeightData {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {R : Finset E} {a : Submodule ℝ E} (HL : TwistedHeightData B U M R a)
    (Bs : TwistedSpace (rationalPoints S) Y) (Us : TwistedUnit Bs)
    (MS : GroupScheme (Spec (CommRingCat.of F))) [IsAffine MS.X.left]
    (Rs : Finset E') (as : Submodule ℝ E') where
  /-- The heights of `L_sc`. -/
  sc : TwistedHeightData Bs Us MS Rs as
  /-- The isometric embedding of Euclidean spaces. -/
  iso : E' →ₗᵢ[ℝ] E
  /-- `iso` matches the roots and Levi spaces of `L_sc` with those of `L`. -/
  comparison : IsLeviCoverComparison iso Rs as R a
  /-- The morphism `L_sc ⟶ L`. -/
  π : S ⟶ G
  /-- Its restriction to the Levi components. -/
  πM : MS ⟶ M
  /-- `π` maps the hyperspecial subgroup of `L_sc` into that of `L`. -/
  level : ∀ k ∈ Us.K, rationalPoints.map π k ∈ U.K
  /-- `π` restricts to `πM` on the Levi components. -/
  embed : ∀ m, rationalPoints.map π (sc.embedM m) = HL.embedM (rationalPoints.map πM m)
  /-- `π` maps the unipotent radical of the chamber of a regular `x` into that of `iso x`. -/
  unipotent : ∀ x, IsRegular Rs as x → ∀ u ∈ sc.N (posSet Rs x),
    rationalPoints.map π u ∈ HL.N (posSet R (iso x))
  /-- `iso` is the map induced by `πM` on the spaces of the Levi components. -/
  project : ∀ h : rationalCharacters MS →+ ℝ,
    iso (sc.project h : E') = (HL.project (h.comp (characterRestrict πM)) : E)

end Heights

/-- **Weights of a Levi subgroup of a simply connected group** (Waldspurger 2009, §4.4, p. 147:
`v^L_R(l) = v^{L_sc}_{R_sc}(l)`). For heights `HL` of `L` and matched heights of `L_sc`, if the
negative heights of `π(l)` form a positive orthogonal set, then the weight of `π(l)` for `L`
equals the weight of `l` for `L_sc`. -/
def LeviCoverWeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M S MS : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [IsAffine S.X.left] [IsAffine MS.X.left] {X : Type v} {Y : Type v'}
    {E' E : Type w'} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {R : Finset E}
    {a : Submodule ℝ E} {HL : TwistedHeightData B U M R a}
    {Bs : TwistedSpace (rationalPoints S) Y} {Us : TwistedUnit Bs} {Rs : Finset E'}
    {as : Submodule ℝ E'} (CS : LeviCoverHeightData HL Bs Us MS Rs as),
    IsRootSet R → IsLeviSpace R a → ∀ l : rationalPoints S,
      IsPositiveOrthogonalSet R a (-HL.height (rationalPoints.map CS.π l)) →
        twistedWeight R a (HL.height (rationalPoints.map CS.π l)) =
          twistedWeight Rs as (CS.sc.height l)

section Groups

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P}

/-- The simply connected cover of the derived group of `D` (Waldspurger 2009, §1.3 and §4.4):
`d : D_der ⟶ D` the derived subgroup and `πD : D_SC ⟶ D_der` its simply connected cover; an
integral model of `D_SC` whose integral points `K_SC` are the preimage of `K_η`; and the preimage
`R_sc` of the Levi subgroup `R` in `D_SC`, with the map `πR : R_sc ⟶ R`. -/
structure CentralizerCover (L : CentralizerLevi C) where
  derived : GroupScheme (Spec (CommRingCat.of F))
  d : derived ⟶ P.D
  cover : GroupScheme (Spec (CommRingCat.of F))
  affine : IsAffineHom cover.X.hom
  πD : cover ⟶ derived
  isCover : IsSimplyConnectedDerivedCover d πD
  model : LocalFieldIntegralModel F cover
  reductive : IsReductive model.group
  level : C.model.integralPoints.comap (rationalPoints.map (πD ≫ d)) = model.integralPoints
  leviSc : GroupScheme (Spec (CommRingCat.of F))
  leviAffine : IsAffineHom leviSc.X.hom
  iR : leviSc ⟶ cover
  representsR : ((SubgroupFunctor.range (L.l ≫ L.p)).comap (πD ≫ d)).IsRepresentedBy iR
  πR : leviSc ⟶ L.R
  leviMap : πR ≫ L.l ≫ L.p = iR ≫ πD ≫ d

attribute [instance] CentralizerCover.affine CentralizerCover.leviAffine

variable {L : CentralizerLevi C}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E}

/-- The preimage `L_sc` in `D_SC` of the Levi subgroup `L_Q` of a face (Waldspurger 2009, §4.4,
p. 144): `incl` represents the preimage of the centralizer of the cocharacter of `L_Q`, `π` is
the map `L_sc ⟶ L_Q`, and `rS` is the inclusion `R_sc ⊆ L_sc`. -/
structure FaceCover (Cv : CentralizerCover L) (FLv : FaceLevi Rr V Q) where
  group : GroupScheme (Spec (CommRingCat.of F))
  affine : IsAffineHom group.X.hom
  incl : group ⟶ Cv.cover
  represents : ((Dynamic.centralizer (CommGroupScheme.groupHom (FLv.ν ≫ V.f) ≫ i₀)).comap
    (Cv.πD ≫ Cv.d)).IsRepresentedBy incl
  π : group ⟶ FLv.group
  map : π ≫ FLv.incl = incl ≫ Cv.πD ≫ Cv.d
  rS : Cv.leviSc ⟶ group
  inLevi : rS ≫ incl = Cv.iR

attribute [instance] FaceCover.affine

variable {Cv : CentralizerCover L} {FLv : FaceLevi Rr V Q}
  {UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group)))}

/-- Heights on `L_sc` are **actual** when they are built on the maps `L_sc ⟶ L_Q` and
`R_sc ⟶ R`, the inclusion `R_sc ⊆ L_sc` and the identity automorphism. -/
def LeviCoverHeightData.IsActual (FC : FaceCover Cv FLv)
    {HL : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group))) UL
      L.R (leviRoots R Q) (Rr.subtorusSpace V.f)}
    {Us : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FC.group)))}
    {E' : Type w'} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {Rs : Finset E'} {as : Submodule ℝ E'}
    (CS : LeviCoverHeightData HL (TwistedSpace.ofAut (MulEquiv.refl _)) Us Cv.leviSc Rs as) :
    Prop :=
  CS.π = FC.π ∧ CS.πM = Cv.πR ∧ CS.sc.embedM = rationalPoints.map FC.rS ∧
    CS.sc.θ = MulEquiv.refl _

/-- Actual heights on `L_sc`, with their Euclidean space `E'`, roots `Rs` and Levi space `as`. -/
structure LeviCoverHeights (FC : FaceCover Cv FLv)
    (HL : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group))) UL
      L.R (leviRoots R Q) (Rr.subtorusSpace V.f))
    (Us : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FC.group)))) where
  E' : Type w'
  [normed : NormedAddCommGroup E']
  [inner : InnerProductSpace ℝ E']
  [finiteDimensional : FiniteDimensional ℝ E']
  Rs : Finset E'
  as : Submodule ℝ E'
  data : LeviCoverHeightData HL (TwistedSpace.ofAut (MulEquiv.refl _)) Us Cv.leviSc Rs as
  actual : data.IsActual FC

attribute [instance] LeviCoverHeights.normed LeviCoverHeights.inner
  LeviCoverHeights.finiteDimensional

end Groups

/-- **The simply connected cover of `D`** (Waldspurger 2009, §1.3, §4.4). For every Levi
subgroup `R` of the connected centralizer `D` there are the simply connected cover of the derived
group of `D` with a hyperspecial model whose integral points are the preimage of `K_η`, and the
preimage `R_sc` of `R`. -/
def CentralizerCoverStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C), Nonempty (CentralizerCover L)

/-- **The Levi subgroups of the faces** (Waldspurger 2009, §4.4, p. 146). For an arrangement of
the centralizer descent, every face `Q` of the chambers of `R` in `𝔞_R` is cut out by a
cocharacter of `A_R` whose centralizer `L_Q` in `D` is represented and contains `R`. -/
def FaceLeviStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C) (A : CentralizerArrangement.{u, v, w, w'} L)
    {Q : Finset A.E}, Q ∈ faces A.R (A.Rr.subtorusSpace A.V.f) →
      Nonempty (FaceLevi A.Rr A.V Q)

/-- **The preimages of the face Levi subgroups** (Waldspurger 2009, §1.3, §4.4). For every face
Levi subgroup `L_Q` of `D` the preimage `L_sc` of `L_Q` in `D_SC` is represented, with its maps
to `L_Q` and from `R_sc`. -/
def FaceCoverStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C) (A : CentralizerArrangement.{u, v, w, w'} L)
    {Q : Finset A.E} (FLv : FaceLevi A.Rr A.V Q) (Cv : CentralizerCover L),
    Nonempty (FaceCover Cv FLv)

/-- **Actual heights on `L_sc`** (Waldspurger 2009, §4.4, pp. 146–147). For an arrangement,
actual heights `FL` on a face Levi subgroup `L_Q` (with `K_L = K_η ∩ L_Q(F)`), and the preimage
`L_sc` of `L_Q` in `D_SC` with `K_{L_sc}` the preimage of `K_L`, there are actual heights on
`L_sc` matched with the heights of `L_Q`. -/
def LeviCoverHeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C) (A : CentralizerArrangement.{u, v, w, w'} L)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (_hK : UD.K = C.model.integralPoints) (_ho : UD.origin = 1)
    (HD : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R A.R
      (A.Rr.subtorusSpace A.V.f))
    {Q : Finset A.E} (FLv : FaceLevi A.Rr A.V Q)
    (UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group))))
    (_hKL : UL.K = UD.K.comap (rationalPoints.map FLv.incl)) (_hoL : UL.origin = 1)
    (FL : LeviFaceHeightData HD Q (TwistedSpace.ofAut (MulEquiv.refl _)) UL)
    (_hFL : FL.IsActual FLv) (Cv : CentralizerCover L) (FC : FaceCover Cv FLv)
    (Us : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FC.group))))
    (_hKs : Us.K = Cv.model.integralPoints.comap (rationalPoints.map FC.incl))
    (_hos : Us.origin = 1),
    Nonempty (LeviCoverHeights FC FL.levi Us)

section Formula

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P}

/-- Positivity of the heights on a face Levi subgroup `L_Q`: under
`CentralizerPositivityStatement`, the negative heights of every `l ∈ L_Q(F)` for the chambers of
`L_Q` form a positive orthogonal set, since they are the heights of `l` in `D` on the chambers
containing the face. -/
theorem LeviFaceHeightData.isPositiveOrthogonalSet_levi
    (hPos : CentralizerPositivityStatement.{u, v, w, w'}) {L : CentralizerLevi C}
    (A : CentralizerArrangement.{u, v, w, w'} L)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (CH : CentralizerHeightData B U M A.R' (A.Rr'.subtorusSpace A.V'.f)
      (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R A.R
      (A.Rr.subtorusSpace A.V.f))
    (hCH : CH.IsActual L A.Rr' A.V' A.Rr A.V) {Q : Finset A.E} (FLv : FaceLevi A.Rr A.V Q)
    {UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group)))}
    (FL : LeviFaceHeightData CH.centralizer Q (TwistedSpace.ofAut (MulEquiv.refl _)) UL)
    (l : rationalPoints FLv.group) :
    IsPositiveOrthogonalSet (leviRoots A.R Q) (A.Rr.subtorusSpace A.V.f) (-FL.levi.height l) := by
  refine isPositiveOrthogonalSet_congr (isPositiveOrthogonalSet_face A.rootSet FLv.mem_faces
    ((hPos T P C L A UD CH hCH).2 (FL.j l))) fun S hS => ?_
  simp only [Pi.neg_apply]
  rw [← FL.height_face A.rootSet FLv.mem_faces hS l FL.N.one_mem UD.K.one_mem, mul_one, mul_one]

/-- **The weight formula of §4.4 on the simply connected cover** (Waldspurger 2009, pp. 143–147).
Take an arrangement `A`, an admissible section `ξ`, actual heights `CH`, for each Levi space `L'`
the Levi subgroup `L_Q` of the face `Q_{L'}` and its preimage `L_sc` in `D_SC`, and the units
`K_L` and `K_{L_sc}`. Under the positivity, face, cover-height and cover-weight statements there
are actual heights on the `L_Q` and on the `L_sc` such that, for `x ∈ D(F)` written as
`x = π(l) u k` with `l ∈ L_sc(F)`, `u ∈ U_Q(F)` and `k ∈ K_η` for every face,
`v_M̃(x) = Σ_{L'} d^G̃_R(M̃, L') v^{L_sc}_{R_sc}(l)`. -/
theorem CentralizerArrangement.twistedWeight_eq_sum_coverWeight
    (hPos : CentralizerPositivityStatement.{u, v, w, w'}) {L : CentralizerLevi C}
    (A : CentralizerArrangement.{u, v, w, w'} L) (hF : LeviFaceHeightStatement.{u, v, w, w'})
    (hCH : LeviCoverHeightStatement.{u, v, w, w'})
    (hCW : LeviCoverWeightStatement.{u, u, u, w'}) {ξ : A.E}
    (hξ : IsTransverseOffset A.R (A.Rr'.subtorusSpace A.V'.f) (A.Rr.subtorusSpace A.V.f) ξ)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (hK : UD.K = C.model.integralPoints) (ho : UD.origin = 1)
    (CH : CentralizerHeightData B U M A.R' (A.Rr'.subtorusSpace A.V'.f)
      (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R A.R
      (A.Rr.subtorusSpace A.V.f))
    (hCHa : CH.IsActual L A.Rr' A.V' A.Rr A.V)
    (FLv : ∀ L' ∈ leviSpaces A.R (A.Rr.subtorusSpace A.V.f), FaceLevi A.Rr A.V
      (descentSection A.R (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R') ξ L'))
    (UL : ∀ L' (hL' : L' ∈ leviSpaces A.R (A.Rr.subtorusSpace A.V.f)),
      TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints (FLv L' hL').group))))
    (hKL : ∀ L' hL', (UL L' hL').K = UD.K.comap (rationalPoints.map (FLv L' hL').incl))
    (hoL : ∀ L' hL', (UL L' hL').origin = 1) (Cv : CentralizerCover L)
    (FC : ∀ L' hL', FaceCover Cv (FLv L' hL'))
    (Us : ∀ L' hL',
      TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints (FC L' hL').group))))
    (hKs : ∀ L' hL',
      (Us L' hL').K = Cv.model.integralPoints.comap (rationalPoints.map (FC L' hL').incl))
    (hos : ∀ L' hL', (Us L' hL').origin = 1) :
    ∃ FL : ∀ L' (hL' : L' ∈ leviSpaces A.R (A.Rr.subtorusSpace A.V.f)),
        LeviFaceHeightData CH.centralizer
          (descentSection A.R (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R') ξ L')
          (TwistedSpace.ofAut (MulEquiv.refl _)) (UL L' hL'),
      (∀ L' hL', (FL L' hL').IsActual (FLv L' hL')) ∧
      ∃ CS : ∀ L' hL', LeviCoverHeights (FC L' hL') (FL L' hL').levi (Us L' hL'),
        ∀ x : rationalPoints P.D,
          ∀ (l : ∀ L' hL', rationalPoints (FC L' hL').group)
            (u k : ∀ L', L' ∈ leviSpaces A.R (A.Rr.subtorusSpace A.V.f) → rationalPoints P.D),
            (∀ L' hL', u L' hL' ∈ (FL L' hL').N ∧ k L' hL' ∈ UD.K ∧
              x = (FL L' hL').j (rationalPoints.map (FC L' hL').π (l L' hL')) * u L' hL' *
                k L' hL') →
            twistedWeight A.R' (A.Rr'.subtorusSpace A.V'.f) (CH.twisted.height (CH.j x)) =
              ∑ L' ∈ (leviSpaces A.R (A.Rr.subtorusSpace A.V.f)).attach,
                (dDescent (A.Rr'.subtorusSpace A.V'.f) (centralSpace A.R')
                    (A.Rr.subtorusSpace A.V.f) L'.1 : ℂ) *
                  twistedWeight (CS L'.1 L'.2).Rs (CS L'.1 L'.2).as
                    ((CS L'.1 L'.2).data.sc.height (l L'.1 L'.2)) := by
  obtain ⟨FL, hFL, hwt⟩ := A.twistedWeight_eq_sum_leviWeight_of_positivity hPos hF weightHull
    WeightProjection.weightProjection hξ UD hK ho CH hCHa FLv UL hKL hoL
  let CS : ∀ L' hL', LeviCoverHeights (FC L' hL') (FL L' hL').levi (Us L' hL') :=
    fun L' hL' => Classical.choice (hCH T P C L A UD hK ho CH.centralizer (FLv L' hL')
      (UL L' hL') (hKL L' hL') (hoL L' hL') (FL L' hL') (hFL L' hL') Cv (FC L' hL') (Us L' hL')
      (hKs L' hL') (hos L' hL'))
  refine ⟨FL, hFL, CS, fun x l u k hdec => ?_⟩
  rw [hwt x (fun L' hL' => rationalPoints.map (FC L' hL').π (l L' hL')) u k hdec]
  refine Finset.sum_congr rfl fun L' _ => ?_
  congr 1
  have hQ := (FLv L'.1 L'.2).mem_faces
  have h := hCW (CS L'.1 L'.2).data (isRootSet_leviRoots A.rootSet hQ)
    (isLeviSpace_leviRoots_of_mem_faces A.rootSet A.leviSpace hQ) (l L'.1 L'.2)
    (LeviFaceHeightData.isPositiveOrthogonalSet_levi hPos A UD CH hCHa (FLv L'.1 L'.2)
      (FL L'.1 L'.2) _)
  rw [(CS L'.1 L'.2).actual.1] at h
  exact h

end Formula

end Langlands.Endoscopy.Weighted
