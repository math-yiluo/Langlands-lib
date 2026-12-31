import Langlands.Stabilization.Local.WeightedPadic.PrimitiveLevel
import Langlands.Representation.Exponents.DiscreteSeriesEmbeddingStandardReductionProof
import Langlands.Representation.Exponents.TemperedIrreducibleDiscreteSeriesProof
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedStatement
import Langlands.Representation.Exponents.LeviInductionReparametrization
import Langlands.Representation.Aubert.General.StandardFamilyStructure
import Langlands.GroupScheme.Rational.LeviAmbientTransport
import Langlands.Representation.Classification.InverseTransposeAnalyticProof

/-! # Reduction of level finiteness to rigidity of discrete supports -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarishChandraSchwartz
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem same_induction {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [LocallyCompactSpace G]
    {P M U Q L V : Subgroup G} (hp : P = Q) (hm : M = L) (hu : U = V)
    (D : IsSemidirectDecomposition P M U) (D' : IsSemidirectDecomposition Q L V)
    (C : IsClosed (U : Set G)) (C' : IsClosed (V : Set G))
    {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (e : M ≃ₜ* A) (f : L ≃ₜ* B) (σ : SmoothRep.{0,0,u} ℂ A) :
    (normalizedInductionFunctor D C).obj (SmoothRep.pullback e σ) =
      (normalizedInductionFunctor D' C').obj (SmoothRep.pullback f
        (SmoothRep.pullback (f.symm.trans ((subgroupCongrContinuous hm.symm).trans e)) σ)) := by
  subst hp hm hu
  exact normalizedInductionFunctor_obj_pullback_congr rfl _ _ _ e
    (f.trans (f.symm.trans ((subgroupCongrContinuous rfl).trans e)))
    (fun x => by simp [subgroupCongrContinuous]; rfl) σ

private theorem same_radical (P Q : ParabolicDatum X.G)
    (h : SubgroupFunctor.range P.p = SubgroupFunctor.range Q.p) :
    pointImage (P.r ≫ P.p) = pointImage (Q.r ≫ Q.p) := by
  have hp := P.hp.isClosedSubgroup.isRepresentedBy_range
  have hq : (SubgroupFunctor.range P.p).IsRepresentedBy Q.p := by
    rw [h]; exact Q.hp.isClosedSubgroup.isRepresentedBy_range
  let e := hp.isoOfIsRepresentedBy hq
  have he : e.hom ≫ Q.p = P.p := hp.isoOfIsRepresentedBy_hom_comp hq
  have hr := (P.hr.1.comp_iso e).range_eq Q.hr.1
  have hu : pointImage (P.r ≫ e.hom) = pointImage Q.r := by
    rw [pointImage_eq_range_carrier, pointImage_eq_range_carrier, hr]
  rw [← he, ← Category.assoc]
  change ((rationalPoints.map Q.p).comp (rationalPoints.map (P.r ≫ e.hom))).range =
    ((rationalPoints.map Q.p).comp (rationalPoints.map Q.r)).range
  rw [MonoidHom.range_comp, MonoidHom.range_comp, show (rationalPoints.map (P.r ≫ e.hom)).range =
      (rationalPoints.map Q.r).range from hu]

theorem Discrete.pullback {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    {σ : SmoothRep.{0,0,u} ℂ G} (hσ : Discrete σ) (e : H ≃ₜ* G) :
    Discrete (SmoothRep.pullback e σ) := by
  refine ⟨(isIrreducible_comp_continuousMulEquiv_iff σ.representation e).mpr hσ.1, ?_⟩
  let : MeasurableSpace (G ⧸ Subgroup.center _) := borel _
  let : BorelSpace (G ⧸ Subgroup.center _) := ⟨rfl⟩
  intro _ _ dg _
  have := (centralQuotientCongr e).isHaarMeasure_map dg
  exact isSquareIntegrableModCenter_comp_continuousMulEquiv σ.representation e dg (hσ.2 _)

private theorem reparametrize (P Q : ParabolicDatum X.G)
    (h : SubgroupFunctor.range P.p = SubgroupFunctor.range Q.p)
    (h' : SubgroupFunctor.range (P.l ≫ P.p) = SubgroupFunctor.range (Q.l ≫ Q.p))
    (τ : TemperedOmega.{u} X) (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))
    (hs : Discrete σ) (ho : Occurs τ P σ) :
    ∃ δ : SmoothRep.{0,0,u} ℂ (rationalPoints Q.M), Discrete δ ∧ Occurs τ Q δ := by
  have hp : pointImage P.p = pointImage Q.p := by
    rw [pointImage_eq_range_carrier, pointImage_eq_range_carrier, h]
  have hm : pointImage (P.l ≫ P.p) = pointImage (Q.l ≫ Q.p) := by
    rw [pointImage_eq_range_carrier, pointImage_eq_range_carrier, h']
  let e := leviPointsEquiv P.p P.l P.hp P.hl
  let f := leviPointsEquiv Q.p Q.l Q.hp Q.hl
  let φ := f.trans ((subgroupCongrContinuous hm.symm).trans e.symm)
  refine ⟨SmoothRep.pullback φ σ,hs.pullback φ,?_⟩
  have he : (induction X P).obj σ = (induction X Q).obj (SmoothRep.pullback φ σ) :=
    same_induction hp hm (same_radical P Q h)
      (isSemidirectDecomposition_pointImage P.p P.l P.r P.hp.isClosedSubgroup P.hr P.hmul)
      (isSemidirectDecomposition_pointImage Q.p Q.l Q.r Q.hp.isClosedSubgroup Q.hr Q.hmul)
      (isClosed_pointImage_comp P.p P.r P.hp.isClosedSubgroup P.hr.1.isClosedSubgroup)
      (isClosed_pointImage_comp Q.p Q.r Q.hp.isClosedSubgroup Q.hr.1.isClosedSubgroup)
      e.symm f.symm σ
  unfold Occurs
  rw [← he]
  exact ho

/-- Rigidity at every discrete embedding of the ordinary representation of the pair. -/
def HasRigidSupports (τ : TemperedOmega.{u} X) : Prop :=
  ∀ (P : ParabolicDatum X.G) (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)),
    Discrete σ → Occurs τ P σ → Rigid X P σ

private def rawEmbedding (X : SourceSpace F) (τ : TemperedOmega.{u} X)
    (P M U : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ X.G) (l : M ⟶ P) (r : U ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
    (hmul : IsIso (subgroupMultiplication l r)) : Prop :=
  haveI := hl.isConnectedReductive.isAffineHom
  letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  haveI := leviPoints_locallyCompactSpace p l hp hl
  haveI := leviPoints_nonarchimedeanGroup p l hp hl
  ∃ σ : SmoothRep.{0,0,u} ℂ (rationalPoints M), σ.IsIrreducible ∧
    (∀ [MeasurableSpace (rationalPoints M ⧸ Subgroup.center _)]
       [BorelSpace (rationalPoints M ⧸ Subgroup.center _)]
       (dg : Measure (rationalPoints M ⧸ Subgroup.center _)) [dg.IsHaarMeasure],
       IsSquareIntegrableModCenter σ.representation dg) ∧
    ∃ f : τ.π.representation.IntertwiningMap
      ((leviInductionFunctor p l r hp hr hl hmul).obj σ).representation, Function.Injective f

private theorem repack (X : SourceSpace F) (τ : TemperedOmega.{u} X) (P : ParabolicDatum X.G)
    (h : rawEmbedding X τ P.P P.M P.U P.p P.l P.r P.hp P.hl P.hr P.hmul) :
    ∃ σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M), Discrete σ ∧ Occurs τ P σ := by
  obtain ⟨σ,hi,hs,ho⟩ := h
  exact ⟨σ, ⟨hi,hs⟩,ho⟩

private theorem bundle (X : SourceSpace F) (τ : TemperedOmega.{u} X)
    (A B : SubgroupFunctor X.G)
    (h : ∃ (P M U : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ X.G) (l : M ⟶ P) (r : U ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r)),
      SubgroupFunctor.range p = A ∧ SubgroupFunctor.range (l ≫ p) = B ∧
      rawEmbedding X τ P M U p l r hp hl hr hmul) :
    ∃ P : ParabolicDatum X.G, SubgroupFunctor.range P.p = A ∧
      SubgroupFunctor.range (P.l ≫ P.p) = B ∧
      ∃ σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M), Discrete σ ∧ Occurs τ P σ := by
  obtain ⟨P,M,U,p,l,r,hp,hl,hr,hmul,h₁,h₂,h₃⟩ := h
  exact ⟨⟨P,M,U,p,l,r,hp,hl,hr,hmul⟩,h₁,h₂,repack X τ ⟨P,M,U,p,l,r,hp,hl,hr,hmul⟩ h₃⟩

variable [CharZero F]

private theorem standard_embedding (hc : NormalizedExponentAnalyticTemperedStatement.{u})
    (X : SourceSpace F) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (a : T.toGrp ⟶ X.G) (ν : cocharacterLattice T) (ha : IsMaximalSplitTorus a)
    (hν : IsGenericCocharacter a ν) (τ : TemperedOmega.{u} X) (hi : τ.π.IsIrreducible) :
    ∃ (J : Set (characterLattice T)) (P : ParabolicDatum X.G), J ⊆ simpleRelativeRoots a ν ∧
      SubgroupFunctor.range P.p = standardParabolic a ν J ∧
      SubgroupFunctor.range (P.l ≫ P.p) = standardLevi a ν J ∧
      ∃ σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M), Discrete σ ∧ Occurs τ P σ := by
  have hT := (hc F X.G X.D.reductive τ.π τ.admissible τ.length
    ⟨τ.unitary.choose⟩).mpr τ.tempered
  have h := (temperedIrreducibleDiscreteSeries F X.G X.D.reductive τ.π hi).mp hT
  have he :=
    (discreteSeriesEmbeddingStandardReduction F X.G X.D.reductive T a ν ha hν τ.π hi).mp h
  obtain ⟨J,hJ,hdata⟩ := he
  obtain ⟨P,hP⟩ := bundle X τ (standardParabolic a ν J) (standardLevi a ν J) hdata
  exact ⟨J,P,hJ,hP⟩

private theorem finite_standard (hc : NormalizedExponentAnalyticTemperedStatement.{u})
    (X : SourceSpace F) {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (d : Weighted.HeightImage X.α ≃+ Λ) (hΛ : FullLattice Λ)
    (H : CompactOpenSubgroup (rationalPoints X.G)) {I : Type*} (τ : I → TemperedOmega.{u} X)
    (hi : ∀ i, (τ i).π.IsIrreducible) (hv : ∀ i, Visible H (τ i))
    (hr : ∀ i, HasRigidSupports (τ i)) : (Set.range fun i => twistClass d (τ i)).Finite := by
  obtain ⟨T,a,ν,ha,hν⟩ := RationalPointFamily.exists_maximalSplitTorus_genericCocharacter X.D.reductive
  choose J P hJ hP hM he using fun i => standard_embedding hc X a ν ha hν (τ i) (hi i)
  have hf : (Set.range J).Finite := by
    apply (ha.isSplitSubtorus.1.finite_simpleRelativeRoots a ν).finite_subsets.subset
    rintro _ ⟨i,rfl⟩
    exact hJ i
  refine finite_by_fibers J _ hf (fun i => ?_)
  let B := {j // J j = J i}
  have hh (j : B) : ∃ σ : SmoothRep.{0,0,u} ℂ (rationalPoints (P i).M),
      Discrete σ ∧ Occurs (τ j.val) (P i) σ := by
    obtain ⟨σ,hs,ho⟩ := he j.val
    apply reparametrize (P j.val) (P i) _ _ (τ j.val) σ hs ho
    · rw [hP,hP,j.property]
    · rw [hM,hM,j.property]
  choose δ hd ho using hh
  exact finite_parabolic X (P i) d hΛ H (I := B) (fun j => τ j.val) (fun j => hi j.val)
    (fun j => hv j.val) δ hd ho (fun j => hr j.val (P i) (δ j) (hd j) (ho j))

/-- The analytic exponent comparison and rigidity of primitive supports suffice
for level finiteness modulo the given imaginary torus. -/
theorem primitiveFiniteness_of_rigidity (hc : NormalizedExponentAnalyticTemperedStatement.{u})
    (hr : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
      [IsNonarchimedeanLocalField k] [CharZero k] (Y : SourceSpace k), AdmissibleCharacter Y →
        ∀ τ : TemperedOmega.{u} Y, Primitive τ → HasRigidSupports τ) : PrimitiveFiniteness.{u} := by
  intro k _ _ _ _ _ Y hY E _ _ Λ d hΛ H
  let S := {τ : TemperedOmega.{u} Y | Primitive τ ∧ Visible H τ}
  have h := finite_standard hc Y d hΛ H (I := S) Subtype.val (fun i => i.property.1.1)
    (fun i => i.property.2) (fun i => hr Y hY i.val i.property.1)
  apply h.subset
  rintro _ ⟨τ,hτ,rfl⟩
  exact ⟨⟨τ,hτ⟩,rfl⟩

end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
