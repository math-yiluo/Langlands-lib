import Langlands.Endoscopy.Weighted.CentralizerArrangement
import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Dynamic.Functoriality

/-!
# The passage to the simply connected cover for the actual heights

Waldspurger §4.4, pp. 144–147: for `l ∈ L_sc(F)`,
`v^{Q_L}_R(l) = v^L_R(l) = v^{L_sc}_{R_sc}(l)`, where `L_sc` and `R_sc` are the preimages of the
Levi subgroups `L ⊇ R` of `D` in the simply connected cover of the derived group of `D`, and the
heights on `L_sc` are taken with respect to the preimage `K_{L_sc}` of `K_L = K_η ∩ L(F)`.
-/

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

section Cover

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E}

/-- **The preimages of `L_Q ⊇ R` in the simply connected cover** (Waldspurger §4.4, p. 144). Maps `D_sc → D_der → D` exhibiting `D_sc` as the simply connected cover of the derived
group of `D`, a subgroup `L_sc` of `D_sc` representing the preimage of the Levi subgroup
`L_Q` of the face, and a subgroup `R_sc` of `L_sc` representing (as a subgroup of `D_sc`) the
preimage of the Levi subgroup `R`, with the induced maps `L_sc → L_Q` and `R_sc → R`. -/
structure CoverLevi (FLv : FaceLevi Rr V Q) where
  derived : GroupScheme (Spec (CommRingCat.of F))
  d : derived ⟶ P.D
  cover : GroupScheme (Spec (CommRingCat.of F))
  π : cover ⟶ derived
  isCover : IsSimplyConnectedDerivedCover d π
  levi : GroupScheme (Spec (CommRingCat.of F))
  leviAffine : IsAffineHom levi.X.hom
  incl : levi ⟶ cover
  πL : levi ⟶ FLv.group
  comm : incl ≫ π ≫ d = πL ≫ FLv.incl
  preimage : ((SubgroupFunctor.range FLv.incl).comap (π ≫ d)).IsRepresentedBy incl
  small : GroupScheme (Spec (CommRingCat.of F))
  smallAffine : IsAffineHom small.X.hom
  rIncl : small ⟶ levi
  πR : small ⟶ L.R
  commR : rIncl ≫ πL = πR ≫ FLv.rL
  preimageR :
    ((SubgroupFunctor.range (L.l ≫ L.p)).comap (π ≫ d)).IsRepresentedBy (rIncl ≫ incl)

attribute [instance] CoverLevi.leviAffine CoverLevi.smallAffine

/-- **The Euclidean realization of the cover** (Waldspurger §4.4, p. 146). A Euclidean space
`Es` realizing the relative roots `Rs` of a split torus `A₀s` of `L_sc`, with the torus
`A_{R_sc}` of the Levi `R_sc`, a map `τ : A_{R_sc} → A_R` compatible with `R_sc → R`, and the
inner product on the cocharacters of `A_{R_sc}` induced from that of `E` through `τ`: this is
the normalization of `𝔞_{R_sc}` deduced from that of `𝔞_R`. -/
structure CoverArrangement {FLv : FaceLevi Rr V Q} (CL : CoverLevi FLv) where
  Es : Type w'
  [normedS : NormedAddCommGroup Es]
  [innerS : InnerProductSpace ℝ Es]
  [finiteDimensionalS : FiniteDimensional ℝ Es]
  A₀s : CommGroupScheme (Spec (CommRingCat.of F))
  i₀s : A₀s.toGrp ⟶ CL.levi
  Rs : Finset Es
  Rrs : RootRealization i₀s Rs
  Vs : LeviTorus Rrs CL.rIncl (𝟙 CL.levi) (MulEquiv.refl _)
  τ : Vs.torus ⟶ V.torus
  compat : Vs.fM ≫ CL.πR = CommGroupScheme.groupHom τ ≫ V.fM
  inner_eq : ∀ ν ν' : cocharacterLattice Vs.torus,
    ⟪Rrs.vector (ν ≫ Vs.f), Rrs.vector (ν' ≫ Vs.f)⟫ =
      ⟪Rr.vector (ν ≫ τ ≫ V.f), Rr.vector (ν' ≫ τ ≫ V.f)⟫

attribute [instance] CoverArrangement.normedS CoverArrangement.innerS
  CoverArrangement.finiteDimensionalS

/-- Heights on `L_sc` are **actual** when they are built on the inclusion `R_sc ⊆ L_sc` with
the identity automorphism, with the pairing and the unipotent radicals of the chambers realized
by the torus `A_{R_sc}` of the arrangement. -/
def CoverArrangement.IsActual {FLv : FaceLevi Rr V Q} {CL : CoverLevi FLv}
    (CA : CoverArrangement.{u, v, w, w'} CL)
    {Us : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi)))}
    (sc : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi))) Us
      CL.small CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f)) : Prop :=
  sc.embedM = rationalPoints.map CL.rIncl ∧ sc.θ = MulEquiv.refl _ ∧
    CA.Rrs.RealizesPairing CA.Vs.f CA.Vs.fM sc.pair ∧
    CA.Rrs.RealizesUnipotent CA.Vs.f sc.N

end Cover

/-- **Existence of the Euclidean realization of the cover** (Waldspurger §4.4, p. 146). For
every face `Q` with its Levi subgroup `L_Q` and every choice of the preimages `L_sc ⊇ R_sc` in
the simply connected cover, there is a `CoverArrangement`. -/
def CoverArrangementStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C)
    {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
    (Rr : RootRealization i₀ R) (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _))
    {Q : Finset E} (FLv : FaceLevi Rr V Q) (CL : CoverLevi FLv),
    Nonempty (CoverArrangement.{u, v, w, w'} CL)

/-- **Actual heights on the cover** (Waldspurger §4.4, pp. 144 and 146). With the model `K_η` of
`D`, the subgroup `K_L = K_η ∩ L_Q(F)` of `L_Q(F)` and its preimage `K_{L_sc}` in `L_sc(F)`,
there are actual height data on `L_sc` for every Euclidean realization of the cover. -/
def CoverHeightStatement : Prop :=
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
    {Q : Finset E} (FLv : FaceLevi Rr V Q)
    (UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group))))
    (_hKL : UL.K = UD.K.comap (rationalPoints.map FLv.incl)) (_hoL : UL.origin = 1)
    (CL : CoverLevi FLv) (CA : CoverArrangement.{u, v, w, w'} CL)
    (Us : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi))))
    (_hKs : Us.K = UL.K.comap (rationalPoints.map CL.πL)) (_hos : Us.origin = 1),
    ∃ sc : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi))) Us
        CL.small CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f), CA.IsActual sc

/-- **The passage to the simply connected cover** (Waldspurger §4.4, p. 147). Take an actual
arrangement `A` (so the inner product is invariant under the relative Weyl group of `D`), height
data on `D`, a face `Q` with its Levi subgroup `L_Q` and actual heights on `L_Q`, the preimages
`L_sc ⊇ R_sc` with a Euclidean realization, a unit of `L_sc` whose subgroup is the preimage of
that of `L_Q`, and actual heights on `L_sc`. Then for every `l ∈ L_sc(F)`, the weight
`v^{L_Q}_R` of the image of `l` in `L_Q(F)` equals the weight `v^{L_sc}_{R_sc}(l)`. -/
def SimplyConnectedPassageStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j)
    (C : CentralizerModel P) (L : CentralizerLevi C) (A : CentralizerArrangement.{u, v, w, w'} L)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (HD : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R A.R
      (A.Rr.subtorusSpace A.V.f))
    {Q : Finset A.E} (FLv : FaceLevi A.Rr A.V Q)
    (UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group))))
    (FL : LeviFaceHeightData HD Q (TwistedSpace.ofAut (MulEquiv.refl _)) UL),
    FL.IsActual FLv →
    ∀ (CL : CoverLevi FLv) (CA : CoverArrangement.{u, v, w, w'} CL)
      (Us : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi)))),
      Us.K = UL.K.comap (rationalPoints.map CL.πL) →
    ∀ sc : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi))) Us
        CL.small CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f),
      CA.IsActual sc →
      ∀ l : rationalPoints CL.levi,
        twistedWeight (leviRoots A.R Q) (A.Rr.subtorusSpace A.V.f)
            (FL.levi.height (rationalPoints.map CL.πL l)) =
          twistedWeight CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f) (sc.height l)

section Weight

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}

/-- **The chain of §4.4 for the actual heights** (Waldspurger, p. 147):
`v^{Q_L}_R(l u k) = v^L_R(l) = v^{L_sc}_{R_sc}(l)`. From the existence of actual heights on the
Levi subgroups of the faces and the passage to the simply connected cover: given actual heights
on `D` and a face `Q` with its Levi subgroup `L_Q`, there are actual heights on `L_Q` such that
for every choice of the cover data, every `l ∈ L_sc(F)` with image `l̄ ∈ L_Q(F)`, `u ∈ U_Q(F)`
and `k ∈ K_η`, the weight `v^Q_R` at `l̄ u k` equals the weight `v^{L_sc}_{R_sc}(l)` of actual
heights on `L_sc`. -/
theorem coverWeight_eq_of_faceLevi (hF : LeviFaceHeightStatement.{u, v, w, w'})
    (hS : SimplyConnectedPassageStatement.{u, v, w, w'})
    (A : CentralizerArrangement.{u, v, w, w'} L)
    (UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))))
    (hK : UD.K = C.model.integralPoints) (ho : UD.origin = 1)
    (HD : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R A.R
      (A.Rr.subtorusSpace A.V.f))
    (hamb : HD.ambient = C.model) (hemb : HD.embedM = rationalPoints.map (L.l ≫ L.p))
    (hθ : HD.θ = MulEquiv.refl _) (hpair : A.Rr.RealizesPairing A.V.f A.V.fM HD.pair)
    (hN : A.Rr.RealizesUnipotent A.V.f HD.N)
    {Q : Finset A.E} (FLv : FaceLevi A.Rr A.V Q)
    (UL : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints FLv.group))))
    (hKL : UL.K = UD.K.comap (rationalPoints.map FLv.incl)) (hoL : UL.origin = 1) :
    ∃ FL : LeviFaceHeightData HD Q (TwistedSpace.ofAut (MulEquiv.refl _)) UL,
      FL.IsActual FLv ∧
      ∀ (CL : CoverLevi FLv) (CA : CoverArrangement.{u, v, w, w'} CL)
        (Us : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi)))),
        Us.K = UL.K.comap (rationalPoints.map CL.πL) →
      ∀ sc : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints CL.levi))) Us
          CL.small CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f),
        CA.IsActual sc →
        ∀ (l : rationalPoints CL.levi) (u : rationalPoints P.D), u ∈ FL.N → ∀ k ∈ UD.K,
          twistedWeight (leviRoots A.R Q) (A.Rr.subtorusSpace A.V.f)
              (fun S => HD.height (FL.j (rationalPoints.map CL.πL l) * u * k) (Q ∪ S)) =
            twistedWeight CA.Rs (CA.Rrs.subtorusSpace CA.Vs.f) (sc.height l) := by
  obtain ⟨FL, hFL, hwt⟩ := leviWeight_eq_of_faceLevi hF UD hK ho A.Rr A.V HD hamb hemb hθ hpair
    hN A.rootSet FLv UL hKL hoL
  exact ⟨FL, hFL, fun CL CA Us hKs sc hsc l u hu k hk =>
    (hwt _ u hu k hk).trans (hS T P C L A UD HD FLv UL FL hFL CL CA Us hKs sc hsc l)⟩

end Weight

end Langlands.Endoscopy.Weighted
