import Langlands.Stabilization.Local.WeightedPadic.PrimitiveSupport
import Langlands.Representation.Exponents.TemperedIrreducibleDiscreteSeriesUniquenessProof
import Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityReduction
import Langlands.Representation.Exponents.ArbitraryParabolicTemperedAmbientTransport
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof

/-! # Twisted transport of discrete inducing data -/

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
  [IsNonarchimedeanLocalField F]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (X : SourceSpace F) (P : ParabolicDatum X.G)

/-- The source character as an open-kernel character. -/
def sourceCharacter : Langlands.Induction.SmoothCharacter ℂ (rationalPoints X.G) :=
  ⟨X.D.ω, isOpen_ker_of_continuous_complex_character X.D.ω
    (Units.isEmbedding_val₀.continuous_iff.mpr X.D.continuous)⟩

/-- Every radical element can be conjugated into the open kernel. -/
theorem radical_le_ker : pointImage (P.r ≫ P.p) ≤ X.D.ω.ker := by
  obtain ⟨χ, hp, -⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical X.D.reductive P.hp P.hl
  rw [pointImage_radical_eq_dynamic dynamicGeometricUnipotentRadical X.D.reductive χ P.hp hp P.hr]
  obtain ⟨g, -, -, hc, -⟩ :=
    BruhatTits.DynamicUnipotentContainment.exists_central_contractingPoint (F := F) χ
  intro x hx
  obtain ⟨n,hn⟩ := (hc {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx)
    (X.D.ω.ker : Set (rationalPoints X.G)) ((sourceCharacter X).isOpen_ker.mem_nhds
      X.D.ω.ker.one_mem)).exists
  have h : X.D.ω ((g ^ n) * x * (g ^ n)⁻¹) = 1 := hn x rfl
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h
  exact h

/-- Twist the inducing representation by the character restricted to the Levi. -/
def leviTwist (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) :=
  σ.twist (leviRestrictedCharacter P.p P.l X.D.ω)
    (isOpen_ker_leviRestrictedCharacter P.p P.l P.hp P.hl
      ⟨X.D.ω,Units.isEmbedding_val₀.continuous_iff.mpr X.D.continuous⟩)

theorem discrete_leviTwist (hω : AdmissibleCharacter X)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) (hs : Discrete σ) :
    Discrete (leviTwist X P σ) := by
  unfold leviTwist
  refine ⟨(SmoothRep.isIrreducible_twist_iff _ _ σ).mpr hs.1, ?_⟩
  intro _ _ dg _
  exact isSquareIntegrableModCenter_unitaryTwist (leviRestrictedCharacter P.p P.l X.D.ω)
    (isOpen_ker_leviRestrictedCharacter P.p P.l P.hp P.hl
      ⟨X.D.ω,Units.isEmbedding_val₀.continuous_iff.mpr X.D.continuous⟩)
    (fun m => hω.1 _) dg (hs.2 dg)

private def twistIso (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) :
    ((induction X P).obj σ).twist X.D.ω (sourceCharacter X).isOpen_ker ≅
      (induction X P).obj (leviTwist X P σ) := by
  let a := leviPointsEquiv P.p P.l P.hp P.hl
  let χ := subgroupSmoothCharacter (sourceCharacter X) (pointImage (P.l ≫ P.p))
  let R := SmoothRep.pullback a.symm σ
  let e := (normalizedInductionCharacterTwistIso
    (isSemidirectDecomposition_pointImage P.p P.l P.r P.hp.isClosedSubgroup P.hr P.hmul)
    (isClosed_pointImage_comp P.p P.r P.hp.isClosedSubgroup P.hr.1.isClosedSubgroup)
    (sourceCharacter X) (radical_le_ker X P)).app R
  have h : (R.twist χ.toMonoidHom χ.isOpen_ker).representation =
      (SmoothRep.pullback a.symm (leviTwist X P σ)).representation := by
    ext x v
    change (X.D.ω (x : rationalPoints X.G) : ℂ) • σ.representation (a.symm x) v =
      (X.D.ω (a (a.symm x) : rationalPoints X.G) : ℂ) • σ.representation (a.symm x) v
    rw [ContinuousMulEquiv.apply_symm_apply]
  exact e ≪≫ (inductionFunctor P.p P.l P.r P.hp P.hr P.hl P.hmul).mapIso
    (SmoothRep.mkIso (A := R.twist χ.toMonoidHom χ.isOpen_ker)
      (B := SmoothRep.pullback a.symm (leviTwist X P σ)) (equivOfRepresentationEq h))

private theorem mem_pull {H : GroupScheme (Spec (CommRingCat.of F))}
    (p : H ⟶ X.G) (e : X.G ≅ X.G) (x : rationalPoints X.G) :
    x ∈ pointImage (p ≫ e.inv) ↔ ambientIsoPointsEquiv e x ∈ pointImage p := by
  have h := mem_pointImage_comp_ambientIso (p ≫ e.inv) e x
  rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h

private def pullIso (e : X.G ≅ X.G) (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) :
    SmoothRep.pullback (ambientIsoPointsEquiv e) ((induction X P).obj σ) ≅
      (leviInductionFunctor (P.p ≫ e.inv) P.l P.r (P.hp.comp_iso e.symm) P.hr P.hl P.hmul).obj σ := by
  let a := leviPointsEquiv P.p P.l P.hp P.hl
  let b := leviPointsEquiv (P.p ≫ e.inv) P.l (P.hp.comp_iso e.symm) P.hl
  have hm : ∀ x, x ∈ pointImage (P.l ≫ P.p ≫ e.inv) ↔
      ambientIsoPointsEquiv e x ∈ pointImage (P.l ≫ P.p) := by
    rw [← Category.assoc]; exact mem_pull X _ _
  have hu : ∀ x, x ∈ pointImage (P.r ≫ P.p ≫ e.inv) ↔
      ambientIsoPointsEquiv e x ∈ pointImage (P.r ≫ P.p) := by
    rw [← Category.assoc]; exact mem_pull X _ _
  let t := GroupTransport.subgroupEquiv (ambientIsoPointsEquiv e) hm
  have ht : t.trans a.symm = b.symm := by
    apply ContinuousMulEquiv.ext
    intro x
    apply a.injective
    rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]
    obtain ⟨y,rfl⟩ := b.surjective x
    rw [ContinuousMulEquiv.symm_apply_apply]
    apply Subtype.ext
    change rationalPoints.map e.hom (rationalPoints.map (P.l ≫ P.p ≫ e.inv) y) =
      rationalPoints.map (P.l ≫ P.p) y
    rw [← pointMap_comp_apply, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let c := GroupTransport.inductionIsoApp
    (isSemidirectDecomposition_pointImage P.p P.l P.r P.hp.isClosedSubgroup P.hr P.hmul)
    (isSemidirectDecomposition_pointImage (P.p ≫ e.inv) P.l P.r
      (P.hp.comp_iso e.symm).isClosedSubgroup P.hr P.hmul)
    (ambientIsoPointsEquiv e) (mem_pull X P.p e) hm hu
    (isClosed_pointImage_comp P.p P.r P.hp.isClosedSubgroup P.hr.1.isClosedSubgroup)
    (isClosed_pointImage_comp (P.p ≫ e.inv) P.r (P.hp.comp_iso e.symm).isClosedSubgroup
      P.hr.1.isClosedSubgroup) (SmoothRep.pullback a.symm σ)
  have h : SmoothRep.pullback t (SmoothRep.pullback a.symm σ) = SmoothRep.pullback b.symm σ :=
    congrArg (fun q => SmoothRep.pullback q σ) ht
  exact c ≪≫ (inductionFunctor (P.p ≫ e.inv) P.l P.r (P.hp.comp_iso e.symm) P.hr P.hl P.hmul).mapIso
    (eqToIso h)

private def originEquiv (τ : TemperedOmega.{u} X) :
    (twist X.D.ω τ.π.representation).Equiv
      (SmoothRep.pullback (ambientIsoPointsEquiv X.α) τ.π).representation := by
  refine Representation.Equiv.mk τ.A ?_
  intro g
  ext v
  change τ.A ((X.D.ω g : ℂ) • τ.π.representation g v) =
    τ.π.representation (rationalPoints.mapEquiv X.α g) (τ.A v)
  rw [map_smul, τ.intertwines]

private theorem conjugate (π : SmoothRep.{0,0,u} ℂ (rationalPoints X.G))
    (hπ : π.IsIrreducible) (δ σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))
    (hd : Discrete δ) (hs : Discrete σ)
    (h₁ : ∃ i : π.representation.IntertwiningMap
      ((induction X P).obj δ).representation, Function.Injective i)
    (h₂ : ∃ i : π.representation.IntertwiningMap
      ((leviInductionFunctor (P.p ≫ X.α.inv) P.l P.r
        (P.hp.comp_iso X.α.symm) P.hr P.hl P.hmul).obj σ).representation, Function.Injective i) :
    ∃ (g : rationalPoints X.G) (β : P.M ≅ P.M),
      β.hom ≫ P.l ≫ P.p ≫ X.α.inv = P.l ≫ P.p ≫ (X.G.innerIso g).hom ∧
      ∃ T : δ ≃ₗ[ℂ] σ, ∀ m v, T (δ.representation m v) =
        σ.representation (rationalPoints.map β.hom m) (T v) :=
  temperedIrreducibleDiscreteSeriesUniqueness F X.G X.D.reductive π hπ
    P.P P.M P.U P.p P.l P.r P.hp P.hl P.hr P.hmul δ hd.1 hd.2 h₁
    P.P P.M P.U (P.p ≫ X.α.inv) P.l P.r (P.hp.comp_iso X.α.symm) P.hl P.hr P.hmul
      σ hs.1 hs.2 h₂

private theorem twist_embedding (τ : TemperedOmega.{u} X)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) (ho : Occurs τ P σ) :
    ∃ i : (twist X.D.ω τ.π.representation).IntertwiningMap
      ((induction X P).obj (leviTwist X P σ)).representation, Function.Injective i := by
  obtain ⟨j,hj⟩ := ho
  let f := SmoothRep.equivOfIso (twistIso X P σ)
  exact ⟨f.toIntertwiningMap.comp (twistIntertwining X.D.ω j), f.injective.comp hj⟩

private theorem pull_embedding_aux {G : Type} [Group G] [TopologicalSpace G]
    (π A B : SmoothRep.{0,0,u} ℂ G) (ω : G →* ℂˣ) (e : G ≃ₜ* G)
    (T : (twist ω π.representation).Equiv (SmoothRep.pullback e π).representation)
    (h : ∃ i : π.representation.IntertwiningMap A.representation, Function.Injective i)
    (c : SmoothRep.pullback e A ≅ B) :
    ∃ i : (twist ω π.representation).IntertwiningMap B.representation, Function.Injective i := by
  obtain ⟨j,hj⟩ := h
  let b := SmoothRep.equivOfIso c
  exact ⟨b.toIntertwiningMap.comp ((SmoothRep.pullbackMap e j).comp T.toIntertwiningMap),
    b.injective.comp (hj.comp T.injective)⟩

private theorem pull_embedding (τ : TemperedOmega.{u} X)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) (ho : Occurs τ P σ) :
    ∃ i : (twist X.D.ω τ.π.representation).IntertwiningMap
      ((leviInductionFunctor (P.p ≫ X.α.inv) P.l P.r
        (P.hp.comp_iso X.α.symm) P.hr P.hl P.hmul).obj σ).representation, Function.Injective i := by
  exact pull_embedding_aux τ.π ((induction X P).obj σ) _ X.D.ω (ambientIsoPointsEquiv X.α)
    (originEquiv X τ) ho (pullIso X P X.α σ)

/-- The twisted operator and uniqueness of discrete support give a twisted
normalizer of the inducing datum, with the prescribed character correction. -/
theorem twisted_transport (hω : AdmissibleCharacter X) (τ : TemperedOmega.{u} X)
    (hi : τ.π.IsIrreducible) (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))
    (hs : Discrete σ) (ho : Occurs τ P σ) :
    ∃ (g : rationalPoints X.G) (β : P.M ≅ P.M) (T : σ ≃ₗ[ℂ] σ),
      β.hom ≫ P.l ≫ P.p = (P.l ≫ P.p) ≫ (adjointAt X.α g).hom ∧
      ∀ m v, σ.representation (rationalPoints.map β.hom m) (T v) =
        (X.D.ω (rationalPoints.map (P.l ≫ P.p) m) : ℂ) • T (σ.representation m v) := by
  obtain ⟨g,β,hβ,T,hT⟩ := conjugate X P (τ.π.twist X.D.ω (sourceCharacter X).isOpen_ker)
    ((SmoothRep.isIrreducible_twist_iff _ _ τ.π).mpr hi) (leviTwist X P σ) σ
    (discrete_leviTwist X P hω σ hs) hs (twist_embedding X P τ σ ho) (pull_embedding X P τ σ ho)
  refine ⟨rationalPoints.map X.α.hom g,β,T,?_,?_⟩
  · have h := congrArg (fun f => f ≫ X.α.hom) hβ
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, innerIso_hom_comp] at h
    rw [Category.assoc]
    exact h
  · intro m v
    exact (hT m v).symm.trans (map_smul T (X.D.ω (rationalPoints.map (P.l ≫ P.p) m) : ℂ)
      (σ.representation m v))

theorem twisted_symmetry (hω : AdmissibleCharacter X) (τ : TemperedOmega.{u} X)
    (hi : τ.π.IsIrreducible) (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))
    (hs : Discrete σ) (ho : Occurs τ P σ) :
    ∃ β ∈ symmetries X P σ, ∃ g : rationalPoints X.G,
      β.hom ≫ P.l ≫ P.p = (P.l ≫ P.p) ≫ (adjointAt X.α g).hom := by
  obtain ⟨g,β,T,h,hT⟩ := twisted_transport X P hω τ hi σ hs ho
  exact ⟨β,⟨g,T,Or.inr ⟨h,hT⟩⟩,g,h⟩

end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
