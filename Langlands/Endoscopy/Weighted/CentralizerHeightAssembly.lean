import Langlands.Endoscopy.Weighted.CentralizerHeightSplit
import Langlands.GroupScheme.IntegralModel.ReductiveModelFibre
import Langlands.Endoscopy.Weighted.CentralizerHeight

/-! # Height data for the centralizer descent from height data on `G` and on `D` -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A₀' : CommGroupScheme (Spec (CommRingCat.of F))}
  {i' : A₀'.toGrp ⟶ G} {R' : Finset E} {A₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}

/-- Height data for the centralizer descent, from height data `tw` on the twisted group and
`ce` on the connected centralizer `D` whose Levi maps are those of `M → G` and `R → D` and
whose unipotent subgroups are those of the chambers of the Levi tori `V'` and `V`. The map
`D(F) → G(F)` and the Levi map `R(F) → M(F)` are the inclusions; the projection of heights is
the hypothesis `hproj`; the splitting `u = u₁ u₂` is `exists_unipotent_split`, under the
negation stability of the relative roots of `A₀` in `D` (`hneg`) and the representability of
the dynamic centralizers of the regular cocharacters of `V'` by `M` (`hreg`). -/
def centralizerHeightData (L : CentralizerLevi C)
    {UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D)))}
    (hK : UD.K = C.model.integralPoints)
    {Rr' : RootRealization i' R'} {V' : LeviTorus Rr' m T.δ.hom T.leviAction}
    {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
    (g : V'.torus ⟶ V.torus)
    (hg : CommGroupScheme.groupHom g ≫ V.fM ≫ L.rM = V'.fM)
    (hκ : ∀ ν : cocharacterLattice V'.torus,
      Rr'.vector (ν ≫ V'.f) = Rr.vector (ν ≫ g ≫ V.f))
    (hneg : ∀ χ ∈ relativeRoots i₀, -χ ∈ relativeRoots i₀)
    (hreg : ∀ ν : cocharacterLattice V'.torus,
      IsRegular R' (Rr'.subtorusSpace V'.f) (Rr'.vector (ν ≫ V'.f)) →
      (Dynamic.centralizer (CommGroupScheme.groupHom (ν ≫ V'.f) ≫ i')).IsRepresentedBy m)
    (tw : TwistedHeightData B U M R' (Rr'.subtorusSpace V'.f))
    (ce : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
      (Rr.subtorusSpace V.f))
    (htwE : tw.embedM = rationalPoints.map m) (htwN : tw.N = Rr'.chamberUnipotent V'.f)
    (hceE : ce.embedM = rationalPoints.map (L.l ≫ L.p))
    (hceN : ce.N = Rr.chamberUnipotent V.f)
    (hproj : ∀ r, (tw.leviHeight (rationalPoints.map L.rM r) : E) =
      (Rr'.subtorusSpace V'.f).starProjection (ce.leviHeight r : E)) :
    CentralizerHeightData B U M R' (Rr'.subtorusSpace V'.f)
      (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
      (Rr.subtorusSpace V.f) where
  twisted := tw
  centralizer := ce
  j := rationalPoints.map P.incl
  level k hk := by
    have hk' : k ∈ U.K.comap (rationalPoints.map P.incl) := by
      rw [C.level, ← hK]
      exact hk
    exact hk'
  leviMap := rationalPoints.map L.rM
  embed r := by
    rw [hceE, htwE]
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom]
    rw [L.inLevi]
  project := hproj
  split h hh S hS hsub u hu := by
    have : Smooth G.X.hom := smooth_of_isReductive_model tw.ambient tw.redG
    have : Smooth M.X.hom := smooth_of_isReductive_model tw.levi tw.redM
    rw [hceN] at hu
    obtain ⟨u₁, u₂, he, hu₂, x, hx, hx1⟩ := exists_unipotent_split (incl := P.incl)
      V' V (by rw [Category.assoc]; exact L.inLevi) hneg hreg g hg hκ hh hS hsub hu
    refine ⟨u₁, u₂, he, ?_, x, ?_, ?_⟩
    · rw [htwN]
      exact hu₂
    · rw [htwE]
      exact hx
    · simp [TwistedHeightData.leviHeight, hx1]

/-- The height data `centralizerHeightData` are actual (`CentralizerHeightData.IsActual`) when
`tw` and `ce` are built on the given models, Levi subgroups and automorphisms, with pairings
realized by the Levi tori. -/
theorem centralizerHeightData_isActual (L : CentralizerLevi C)
    {UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D)))}
    (hK : UD.K = C.model.integralPoints)
    {Rr' : RootRealization i' R'} {V' : LeviTorus Rr' m T.δ.hom T.leviAction}
    {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
    (g : V'.torus ⟶ V.torus)
    (hg : CommGroupScheme.groupHom g ≫ V.fM ≫ L.rM = V'.fM)
    (hκ : ∀ ν : cocharacterLattice V'.torus,
      Rr'.vector (ν ≫ V'.f) = Rr.vector (ν ≫ g ≫ V.f))
    (hneg : ∀ χ ∈ relativeRoots i₀, -χ ∈ relativeRoots i₀)
    (hreg : ∀ ν : cocharacterLattice V'.torus,
      IsRegular R' (Rr'.subtorusSpace V'.f) (Rr'.vector (ν ≫ V'.f)) →
      (Dynamic.centralizer (CommGroupScheme.groupHom (ν ≫ V'.f) ≫ i')).IsRepresentedBy m)
    (tw : TwistedHeightData B U M R' (Rr'.subtorusSpace V'.f))
    (ce : TwistedHeightData (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R R
      (Rr.subtorusSpace V.f))
    (htwE : tw.embedM = rationalPoints.map m) (htwN : tw.N = Rr'.chamberUnipotent V'.f)
    (hceE : ce.embedM = rationalPoints.map (L.l ≫ L.p))
    (hceN : ce.N = Rr.chamberUnipotent V.f)
    (hproj : ∀ r, (tw.leviHeight (rationalPoints.map L.rM r) : E) =
      (Rr'.subtorusSpace V'.f).starProjection (ce.leviHeight r : E))
    (htwA : tw.ambient = T.ambient) (htwL : tw.levi = T.levi) (htwθ : tw.θ = T.leviAction)
    (htwP : Rr'.RealizesPairing V'.f V'.fM tw.pair)
    (hceA : ce.ambient = C.model) (hceθ : ce.θ = MulEquiv.refl _)
    (hceP : Rr.RealizesPairing V.f V.fM ce.pair) :
    (centralizerHeightData L hK g hg hκ hneg hreg tw ce htwE htwN hceE hceN hproj).IsActual
      L Rr' V' Rr V := by
  have : Smooth G.X.hom := smooth_of_isReductive_model tw.ambient tw.redG
  exact ⟨htwA, htwL, htwE, htwθ, htwP, htwN ▸ Rr'.realizesUnipotent_chamberUnipotent V'.f, hceA, hceE,
    hceθ, hceP, hceN ▸ Rr.realizesUnipotent_chamberUnipotent V.f, rfl, rfl⟩

end Langlands.Endoscopy.Weighted
