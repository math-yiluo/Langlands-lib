import Langlands.Endoscopy.Weighted.CentralizerRealization

/-! # Actual Levi faces of the centralizer and the face identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology
open Classical

universe u v w w'

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Face

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}

/-- The Levi subgroup `L_Q` of `D` at a face `Q` of the chambers of `R` in `𝔞_R`: the
centralizer in `D` of a cocharacter `ν` of `A_R` whose vector cuts out `Q`, with the inclusion
`R ⊆ L_Q`. -/
structure FaceLevi (Rr : RootRealization i₀ R)
    (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)) (Q : Finset E) where
  ν : cocharacterLattice V.torus
  face : posSet R (Rr.vector (ν ≫ V.f)) = Q
  group : GroupScheme (Spec (CommRingCat.of F))
  affine : IsAffineHom group.X.hom
  incl : group ⟶ P.D
  represents :
    (Dynamic.centralizer (CommGroupScheme.groupHom (ν ≫ V.f) ≫ i₀)).IsRepresentedBy incl
  rL : L.R ⟶ group
  inLevi : rL ≫ incl = L.l ≫ L.p

attribute [instance] FaceLevi.affine

variable {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E}

omit [FiniteDimensional ℝ E] in
/-- The face of a `FaceLevi` is a face of the chambers of `R` in `𝔞_R`. -/
theorem FaceLevi.mem_faces (FLv : FaceLevi Rr V Q) : Q ∈ faces R (Rr.subtorusSpace V.f) := by
  rw [← FLv.face]
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
    _, Rr.vector_mem_subtorusSpace V.f FLv.ν, rfl⟩

/-- Heights on `L_Q` are **actual** when they are built on the inclusions `L_Q ⊆ D` and
`R ⊆ L_Q`, with `N` the unipotent radical `U_Q` of the parabolic subgroup of `ν`, and with the
pairing and the unipotent radicals of the chambers of `L_Q` realized by `A_R`. -/
def LeviFaceHeightData.IsActual (FLv : FaceLevi Rr V Q)
    {UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D)))}
    {HD : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
      (Rr.subtorusSpace V.f)}
    {UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group)))}
    (FL : LeviFaceHeightData HD Q (TwistedSpace.ofAut (MulEquiv.refl _)) UL) : Prop :=
  FL.j = rationalPoints.map FLv.incl ∧
    FL.N = (Dynamic.unipotent (CommGroupScheme.groupHom (FLv.ν ≫ V.f) ≫ i₀)).rationalPoints ∧
    FL.levi.embedM = rationalPoints.map FLv.rL ∧ FL.levi.θ = MulEquiv.refl _ ∧
    Rr.RealizesPairing V.f V.fM FL.levi.pair ∧
    ∀ ν' : cocharacterLattice V.torus,
      IsRegular (leviRoots R Q) (Rr.subtorusSpace V.f) (Rr.vector (ν' ≫ V.f)) →
        FL.levi.N (posSet (leviRoots R Q) (Rr.vector (ν' ≫ V.f))) =
          (Dynamic.unipotent (CommGroupScheme.groupHom ν' ≫ V.fM ≫ FLv.rL)).rationalPoints

end Face

/-- **Actual heights on the Levi subgroups of the faces** (Waldspurger §4.4, p. 146). Take the
data of `CentralizerHeightStatement` on the side of `D`: the model `K_η`, the Levi `R`, a root
realization with the torus `A_R`, and height data on `D` built on them. For a face `Q` with its
Levi subgroup `L_Q` and the subgroup `K_η ∩ L_Q(F)`, there are height data on `L_Q` for the
face `Q`, as in `LeviFaceHeightData`, that are actual. -/
def LeviFaceHeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (_hK : UD.K = C.model.integralPoints) (_ho : UD.origin = 1)
    {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
    (Rr : RootRealization i₀ R) (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
    (HD : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
      (Rr.subtorusSpace V.f))
    (_hamb : HD.ambient = C.model) (_hemb : HD.embedM = rationalPoints.map (L.l ≫ L.p))
    (_hθ : HD.θ = MulEquiv.refl _) (_hpair : Rr.RealizesPairing V.f V.fM HD.pair)
    (_hN : Rr.RealizesUnipotent V.f HD.N)
    {Q : Finset E} (FLv : FaceLevi Rr V Q)
    (UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group))))
    (_hKL : UL.K = UD.K.comap (rationalPoints.map FLv.incl)) (_hoL : UL.origin = 1),
    ∃ FL : LeviFaceHeightData HD Q (TwistedSpace.ofAut (MulEquiv.refl _)) UL,
      FL.IsActual FLv

section Weight

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}

/-- **The face identity of §4.4 for the actual heights** (Waldspurger §4.4, p. 147). Given the
actual heights on `D` and a face `Q` with its Levi subgroup `L_Q`, there are actual heights on
`L_Q` such that for `l ∈ L_Q(F)`, `u ∈ U_Q(F)` and `k ∈ K_η`, the weight `v^Q_R` at `l u k` (the
weight of the heights of `l u k` on the chambers containing `Q`) is the weight `v^{L_Q}_R(l)` of
the heights of `l` in `L_Q`. -/
theorem leviWeight_eq_of_faceLevi (hF : LeviFaceHeightStatement.{u, v, w, w'})
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (hK : UD.K = C.model.integralPoints) (ho : UD.origin = 1)
    (Rr : RootRealization i₀ R) (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
    (HD : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
      (Rr.subtorusSpace V.f))
    (hamb : HD.ambient = C.model) (hemb : HD.embedM = rationalPoints.map (L.l ≫ L.p))
    (hθ : HD.θ = MulEquiv.refl _) (hpair : Rr.RealizesPairing V.f V.fM HD.pair)
    (hN : Rr.RealizesUnipotent V.f HD.N) (hR : IsRootSet R)
    {Q : Finset E} (FLv : FaceLevi Rr V Q)
    (UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group))))
    (hKL : UL.K = UD.K.comap (rationalPoints.map FLv.incl)) (hoL : UL.origin = 1) :
    ∃ FL : LeviFaceHeightData HD Q (TwistedSpace.ofAut (MulEquiv.refl _)) UL,
      FL.IsActual FLv ∧
      ∀ (l : rationalPoints FLv.group) (u : rationalPoints P.D), u ∈ FL.N →
        ∀ k ∈ UD.K,
          twistedWeight (leviRoots R Q) (Rr.subtorusSpace V.f)
              (fun S => HD.height (FL.j l * u * k) (Q ∪ S)) =
            twistedWeight (leviRoots R Q) (Rr.subtorusSpace V.f) (FL.levi.height l) := by
  obtain ⟨FL, hFL⟩ := hF T P C L UD hK ho Rr V HD hamb hemb hθ hpair hN FLv UL hKL hoL
  exact ⟨FL, hFL, fun l u hu k hk =>
    twistedWeight_congr fun S hS => FL.height_face hR FLv.mem_faces hS l hu hk⟩

end Weight

end Langlands.Endoscopy.Weighted
