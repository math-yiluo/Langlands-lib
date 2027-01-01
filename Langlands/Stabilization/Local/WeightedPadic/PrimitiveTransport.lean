import Langlands.Stabilization.Local.WeightedPadic.PrimitiveIntermediate

/-! # Pullback and character twist for a measured Levi -/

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


open private twistIso originEquiv from Langlands.Stabilization.Local.WeightedPadic.PrimitiveSymmetry
variable {X Y : SourceSpace F} (L : SourceLevi X Y)

/-- Twist by the measured source character. -/
abbrev twisting (X : SourceSpace F) :=
  SmoothRep.twistFunctor.{0,0,u} X.D.ω (sourceCharacter X).isOpen_ker

/-- Pullback by the automorphism at the chosen origin. -/
abbrev pulling (X : SourceSpace F) : SmoothRep.{0,0,u} ℂ (rationalPoints X.G) ⥤
    SmoothRep.{0,0,u} ℂ (rationalPoints X.G) :=
  SmoothRep.pullbackFunctor (ambientIsoPointsEquiv X.α)

private theorem stable_parabolic {G : Type} [Group G] [TopologicalSpace G]
    {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) (e : G ≃ₜ* G)
    (hm : ∀ x, x ∈ M ↔ e x ∈ M) (hu : ∀ x, x ∈ U ↔ e x ∈ U) :
    ∀ x, x ∈ P ↔ e x ∈ P := by
  have step (b : G ≃ₜ* G) (hb : ∀ x, x ∈ M → b x ∈ M) (hc : ∀ x, x ∈ U → b x ∈ U)
      (x : G) (hx : x ∈ P) : b x ∈ P := by
    let m := h.projection ⟨x,hx⟩
    have hn : (m : G)⁻¹ * x ∈ U := h.projection_inv_mul_mem ⟨x,hx⟩
    have hi := P.mul_mem (h.levi_le (hb _ m.property)) (h.unipotent_le (hc _ hn))
    rwa [← map_mul,mul_inv_cancel_left] at hi
  intro x
  refine ⟨step e (fun y => (hm y).mp) (fun y => (hu y).mp) x,fun hx => ?_⟩
  have hp := step e.symm (fun y hy => (hm _).mpr (by simpa using hy))
    (fun y hy => (hu _).mpr (by simpa using hy)) (e x) hx
  simpa using hp

private theorem stable_image {M : GroupScheme (Spec (CommRingCat.of F))}
    (j : M ⟶ X.G) (β : M ≅ M) (e : X.G ≅ X.G) (he : β.hom ≫ j = j ≫ e.hom) :
    ∀ x, x ∈ pointImage j ↔ ambientIsoPointsEquiv e x ∈ pointImage j := by
  have h (y : rationalPoints M) : rationalPoints.map j (rationalPoints.map β.hom y) =
      ambientIsoPointsEquiv e (rationalPoints.map j y) := by
    rw [← pointMap_comp_apply,he,pointMap_comp_apply]; rfl
  intro x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,h y⟩
  · rintro ⟨y,hy⟩
    obtain ⟨v,rfl⟩ := (rationalPoints.mapEquiv β).surjective y
    exact ⟨v,(ambientIsoPointsEquiv e).injective ((h v).symm.trans hy)⟩

private theorem character (x : rationalPoints Y.G) :
    Y.D.ω x = X.D.ω (rationalPoints.map (L.L.levi ≫ L.L.incl) x) := by
  rw [L.measures.character,← L.L.points]; rfl

def twist_induce (ρ : SmoothRep.{0,0,u} ℂ (rationalPoints Y.G)) :
    (twisting X).obj ((induce L).obj ρ) ≅ (induce L).obj ((twisting Y).obj ρ) := by
  let a := leviPointsEquiv L.L.incl L.L.levi L.L.parabolic L.L.rational
  let χ := subgroupSmoothCharacter (sourceCharacter X) (pointImage (L.L.levi ≫ L.L.incl))
  let R := SmoothRep.pullback a.symm ρ
  have hr : pointImage (L.L.radical ≫ L.L.incl) ≤ X.D.ω.ker := by
    simpa only [L.L.range] using L.measures.radical
  let e := (normalizedInductionCharacterTwistIso
    (isSemidirectDecomposition_pointImage L.L.incl L.L.levi L.L.radical
      L.L.parabolic.isClosedSubgroup L.L.unipotent L.L.decomposition)
    (isClosed_pointImage_comp L.L.incl L.L.radical L.L.parabolic.isClosedSubgroup
      L.L.unipotent.1.isClosedSubgroup) (sourceCharacter X) hr).app R
  have h : (R.twist χ.toMonoidHom χ.isOpen_ker).representation =
      (SmoothRep.pullback a.symm ((twisting Y).obj ρ)).representation := by
    ext x v
    change (X.D.ω (x : rationalPoints X.G) : ℂ) • ρ.representation (a.symm x) v =
      (Y.D.ω (a.symm x) : ℂ) • ρ.representation (a.symm x) v
    rw [character L]
    change _ = (X.D.ω (a (a.symm x) : rationalPoints X.G) : ℂ) • ρ.representation (a.symm x) v
    rw [ContinuousMulEquiv.apply_symm_apply]
  exact e ≪≫ (inductionFunctor L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.unipotent
    L.L.rational L.L.decomposition).mapIso (SmoothRep.mkIso (A := R.twist χ.toMonoidHom χ.isOpen_ker)
      (B := SmoothRep.pullback a.symm ((twisting Y).obj ρ)) (equivOfRepresentationEq h))

def pull_induce (ρ : SmoothRep.{0,0,u} ℂ (rationalPoints Y.G)) :
    SmoothRep.pullback (ambientIsoPointsEquiv (adjointAt X.α L.L.z)) ((induce L).obj ρ) ≅
      (induce L).obj ((pulling Y).obj ρ) := by
  let e := adjointAt X.α L.L.z
  let b := ambientIsoPointsEquiv e
  let a := leviPointsEquiv L.L.incl L.L.levi L.L.parabolic L.L.rational
  have hm := stable_image (X := X) (L.L.levi ≫ L.L.incl) Y.α e L.L.twist
  have hs := L.L.square 1
  rw [L.L.origin,map_one,one_mul] at hs
  have hu := stable_image (X := X) (L.L.radical ≫ L.L.incl) (L.L.action 1) e hs
  let t := GroupTransport.subgroupEquiv b hm
  have ht : t.trans a.symm = a.symm.trans (ambientIsoPointsEquiv Y.α) := by
    apply ContinuousMulEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := a.surjective x
    apply a.injective
    rw [ContinuousMulEquiv.trans_apply,ContinuousMulEquiv.trans_apply,
      ContinuousMulEquiv.apply_symm_apply,ContinuousMulEquiv.symm_apply_apply]
    apply Subtype.ext
    change rationalPoints.map e.hom (rationalPoints.map (L.L.levi ≫ L.L.incl) y) =
      rationalPoints.map (L.L.levi ≫ L.L.incl) (rationalPoints.map Y.α.hom y)
    rw [← pointMap_comp_apply,← pointMap_comp_apply,L.L.twist]
  have hd := isSemidirectDecomposition_pointImage L.L.incl L.L.levi L.L.radical
    L.L.parabolic.isClosedSubgroup L.L.unipotent L.L.decomposition
  have hc := isClosed_pointImage_comp L.L.incl L.L.radical L.L.parabolic.isClosedSubgroup
    L.L.unipotent.1.isClosedSubgroup
  let c := GroupTransport.inductionIsoApp hd hd b (stable_parabolic hd b hm hu) hm hu hc hc
    (SmoothRep.pullback a.symm ρ)
  have h : SmoothRep.pullback t (SmoothRep.pullback a.symm ρ) =
      SmoothRep.pullback a.symm ((pulling Y).obj ρ) := congrArg (fun q => SmoothRep.pullback q ρ) ht
  exact c ≪≫ (inductionFunctor L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.unipotent
    L.L.rational L.L.decomposition).mapIso (eqToIso h)

/-- Stability of an induction implies that inducing the two transports of
its coefficient gives isomorphic representations. -/
def induced_symmetry (τ : TemperedOmega.{u} X) (ρ : SmoothRep.{0,0,u} ℂ (rationalPoints Y.G))
    (e : τ.π ≅ (induce L).obj ρ) :
    (induce L).obj ((twisting Y).obj ρ) ≅ (induce L).obj ((pulling Y).obj ρ) := by
  let t : (twisting X).obj τ.π ≅ (pulling X).obj τ.π := SmoothRep.mkIso (originEquiv X τ)
  let b := SmoothRep.pullbackFunctor (ambientIsoPointsEquiv (adjointAt X.α L.L.z))
  let j : (pulling X).obj τ.π ≅ b.obj τ.π := (pulling X).mapIso (innerIsoRep X τ.π L.L.z)
  exact (twist_induce L ρ).symm ≪≫ (twisting X).mapIso e.symm ≪≫ t ≪≫ j ≪≫ b.mapIso e ≪≫
    pull_induce L ρ

namespace Intermediate
variable {L} {P : ParabolicDatum X.G} (A : Intermediate P L)
  (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))

private theorem restrict_square (hA : A.OverPoint 1) (β : P.M ≅ P.M)
    (hb : β.hom ≫ P.l ≫ P.p = (P.l ≫ P.p) ≫ (adjointAt X.α L.L.z).hom) :
    (A.e ≪≫ β ≪≫ A.e.symm).hom ≫ A.S.l ≫ A.S.p = A.S.l ≫ A.S.p ≫ Y.α.hom := by
  have := (L.L.rational.isClosedSubgroup.comp L.L.parabolic.isClosedSubgroup).mono_overHom
  apply Grp.hom_ext
  apply (cancel_mono (L.L.levi ≫ L.L.incl).hom.hom).mp
  rw [← Grp.comp_hom_hom,← Grp.comp_hom_hom]
  suffices (A.e ≪≫ β ≪≫ A.e.symm).hom ≫ A.S.l ≫ A.S.p ≫ L.L.levi ≫ L.L.incl =
      A.S.l ≫ A.S.p ≫ Y.α.hom ≫ L.L.levi ≫ L.L.incl by
    simp only [Category.assoc,this]
  rw [← A.base hA,L.L.twist]
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc]
  rw [hb,Category.assoc P.l,reassoc_of% A.base hA]

private theorem twist_discrete (hX : AdmissibleCharacter X) (hs : Discrete σ) :
    Discrete (leviTwist Y A.S (A.coeff σ)) := by
  have hd := A.discrete σ hs
  have hu (m : rationalPoints Y.G) : ‖(Y.D.ω m : ℂ)‖ = 1 := by
    rw [character L]; exact hX.1 _
  unfold leviTwist
  refine ⟨(SmoothRep.isIrreducible_twist_iff _ _ _).mpr hd.1,?_⟩
  intro _ _ dg _
  exact isSquareIntegrableModCenter_unitaryTwist (leviRestrictedCharacter A.S.p A.S.l Y.D.ω)
    (isOpen_ker_leviRestrictedCharacter A.S.p A.S.l A.S.hp A.S.hl
      ⟨Y.D.ω,Units.isEmbedding_val₀.continuous_iff.mpr Y.D.continuous⟩)
    (fun m => hu _) dg (hd.2 dg)

/-- The entire intermediate induction is stable with the restricted character. -/
theorem symmetry (hX : AdmissibleCharacter X) (hs : Discrete σ) (hL : Confines X P σ L)
    (hA : A.OverPoint 1) : Nonempty ((twisting Y).obj (A.rep σ) ≅ (pulling Y).obj (A.rep σ)) := by
  obtain ⟨β,T,hb,hT⟩ := hL.2.2
  let φ := A.e ≪≫ β ≪≫ A.e.symm
  have ht : ∀ m v, T ((leviTwist Y A.S (A.coeff σ)).representation m v) =
      (A.coeff σ).representation (rationalPoints.map φ.hom m) (T v) := by
    intro m v
    change T ((Y.D.ω (rationalPoints.map (A.S.l ≫ A.S.p) m) : ℂ) •
      σ.representation (rationalPoints.map A.e.hom m) v) =
      σ.representation (rationalPoints.map A.e.hom (rationalPoints.map φ.hom m)) (T v)
    have he : φ.hom ≫ A.e.hom = A.e.hom ≫ β.hom := by simp [φ]
    rw [← pointMap_comp_apply,he,pointMap_comp_apply A.e.hom β.hom,hT,map_smul,character L,
      ← pointMap_comp_apply,← pointMap_comp_apply,Category.assoc,A.base hA]
  obtain ⟨j⟩ := associated_iso Y A.S _ A.S (A.coeff σ) (A.twist_discrete σ hX hs) Y.α φ
    (A.restrict_square hA β hb) T ht
  exact ⟨twistIso Y A.S (A.coeff σ) ≪≫ j⟩

end Intermediate
end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
