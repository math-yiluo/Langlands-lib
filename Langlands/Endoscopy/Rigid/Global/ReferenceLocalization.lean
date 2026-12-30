import Langlands.Endoscopy.Rigid.Global.RationalConjugate

/-! # Local stable conjugates attached to a global reference lift -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  (v : Place F) {G H : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso G H (pointTest F (AlgebraicClosure F))}

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure (Completion v)
local notation "A" => CommAlgCat.of F (AlgebraicClosure F)
local notation "Av" => CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v))

/-- Extension of a Galois-fixed point along the chosen place. -/
def rationalAtPlace (δ : RationalPoint K G) :
    RationalPoint M (baseChanged F (Completion v) G) :=
  ⟨localizePoint ιF v G δ.val, fun σ => by rw [← localizePoint_smul, δ.property]⟩

theorem completedIso_apply (x : G.affinePoints A) :
    isoPoints (completedIso ιF v ψ) (localizePoint ιF v G x) =
      localizePoint ιF v H (isoPoints ψ x) := by
  apply (baseChangePointsEquiv (baseMap F (Completion v)) H
    (pointTest (Completion v) M)).injective
  unfold completedIso isoPoints
  rw [LocalGroupIso.baseChangeFamily_toFun, LocalGroupIso.refine_toFun,
    _root_.CategoryTheory.Functor.map_id, Category.id_comp, completionArrow_point,
    completionArrow_point, ← ψ.naturality, Category.comp_id]

namespace CoverDiagram.ReferenceLift

variable {ιF} {B : CoverDiagram G} {hH : IsConnectedReductive H} {hψ : IsGeometricInner ψ}
  {E : PExtension ιF} {W : LocalExtensions F} {c : B.Family hH hψ E W}
  {s : Choice F G} {δ : RationalPoint (AlgebraicClosure F) G}
  {δ' : RationalPoint (AlgebraicClosure F) H}
  (d : ReferenceLift c s δ δ')

local notation "π₀" => B.sc.affinePointsTarget B.toGroup A

theorem conj_eq_atPlace :
    isoPoints (completedIso ιF v ψ) (localizePoint ιF v G (π₀ d.conj) *
      localizePoint ιF v G δ.val * (localizePoint ιF v G (π₀ d.conj))⁻¹) =
        localizePoint ιF v H δ'.val := by
  rw [← map_inv, ← map_mul, ← map_mul, completedIso_apply, d.conj_eq]

theorem smooth_atPlace : IsLocallyConstant fun σ : M ≃ₐ[Completion v] M =>
    σ • localizePoint ιF v G (π₀ d.conj) := by
  have h := (completedReductivePair_valid B.groupPair v B.groupPair_valid).reductive
  have : IsAffineHom (baseChanged F (Completion v) G).X.hom := h.isAffineHom
  have : Smooth (baseChanged F (Completion v) G).X.hom := h.smooth
  exact isLocallyConstant_smul_affinePoint (Completion v) M (baseChanged F (Completion v) G) _

/-- The stable conjugate over the completion with the image of the same conjugator. -/
def atPlace : StableConjugate (B.localTwist hH hψ c v) (rationalAtPlace ιF v δ) :=
  ⟨(rationalAtPlace ιF v δ').val, (rationalAtPlace ιF v δ').property,
    localizePoint ιF v G (π₀ d.conj), d.conj_eq_atPlace v, d.smooth_atPlace v⟩

local notation "T" => B.scTorusPair s
local notation "U" => B.groupTorusPair s
local notation "Sv" => baseChanged F (Completion v) s.torus.toGrp
local notation "Svsc" => baseChanged F (Completion v)
  (CommGroupScheme.toGrp (Choice.scTorus (B.withCover s)))
local notation "Gvsc" => baseChanged F (Completion v) B.sc
local notation "iv" => atCompletion v s.inclusion
local notation "jv" => atCompletion v (Choice.scInclusion (B.withCover s))
local notation "fv" => atCompletion v (CommGroupScheme.groupHom (Choice.scToTorus (B.withCover s)))
local notation "pv" => atCompletion v B.toGroup

/-- A representative of the projected class on the local torus. -/
def projectedCocycle : Rigid.RigidCocycle (W v) _ (pointSubgroup M (atCompletion v (U).z)) :=
  localSchemePush (B.torus_square s)
    (localizeCocycle (c.maps v) (schemeCoefficientMap ιF v (T).z) d.cocycle)

theorem projectedClass_eq :
    B.projectedClass s c.maps v (RigidH1.mk E d.cocycle) =
      Rigid.RigidH1.mk (W v) (d.projectedCocycle v) := rfl

private theorem sc_square (x : (Svsc).affinePoints Av) :
    (Sv).affinePointsTarget iv Av ((Svsc).affinePointsTarget fv Av x) =
      (Gvsc).affinePointsTarget pv Av ((Svsc).affinePointsTarget jv Av x) := by
  have h : jv ≫ pv = fv ≫ iv :=
    square_atCompletion (show (B.withCover s).scInclusion ≫ B.toGroup =
      CommGroupScheme.groupHom (B.withCover s).scToTorus ≫ s.inclusion from
        (B.withCover s).scInclusion_comp) v
  have hh : (jv).hom.hom ≫ (pv).hom.hom = (fv).hom.hom ≫ (iv).hom.hom :=
    congrArg (fun f => f.hom.hom) h
  change (x ≫ (fv).hom.hom) ≫ (iv).hom.hom = (x ≫ (jv).hom.hom) ≫ (pv).hom.hom
  rw [Category.assoc, Category.assoc, hh]

theorem projectedCocycle_apply (w : (W v).carrier) :
    (Sv).affinePointsTarget iv Av ((d.projectedCocycle v).val.val w) =
      (d.atPlace v).conj⁻¹ * (B.localTwist hH hψ c v).cocycle.val.val w *
        (W v).proj w • (d.atPlace v).conj := by
  let x := localizeCocycle (c.maps v) (schemeCoefficientMap ιF v (T).z) d.cocycle
  change (Sv).affinePointsTarget iv Av ((Svsc).affinePointsTarget fv Av (x.val.val w)) =
    (localizePoint ιF v G (π₀ d.conj))⁻¹ *
      (Gvsc).affinePointsTarget pv Av ((c.lift.atPlace (c.maps v)).val.val w) *
        (W v).proj w • localizePoint ιF v G (π₀ d.conj)
  rw [sc_square, localizePoint_target]
  exact (congrArg ((Gvsc).affinePointsTarget pv Av) (d.lift.atPlace (c.maps v) w)).trans
    (by rw [map_mul, map_mul, map_inv, affinePointsTarget_smul]; rfl)

/-- Any equivariant identification induced by the torus inclusion sends the
projected class to the invariant of the localized stable conjugate. -/
theorem map_projectedClass
    (hsurj : ∀ a : Level (Completion v) M, Function.Surjective
      (levelProj (F := Completion v) («K» := M) a))
    (κ : (Sv).affinePoints Av →* ↥(pointCentralizer (rationalAtPlace ιF v δ).val))
    (hκσ : ∀ (σ : M ≃ₐ[Completion v] M) x, κ (σ • x) = σ • κ x)
    (hκZ : ∀ x ∈ pointSubgroup M (atCompletion v (U).z),
      κ x ∈ (pointSubgroup M (atCompletion v B.derivedCenterInGroup)).subgroupOf
        (pointCentralizer (rationalAtPlace ιF v δ).val))
    (hκ : ∀ x, (κ x).val = (Sv).affinePointsTarget iv Av x) :
    Rigid.RigidH1.map (W v) κ hκσ hκZ (B.projectedClass s c.maps v (RigidH1.mk E d.cocycle)) =
      invariant (B.derivedCenter_central.baseChange (baseMap F (Completion v))) hsurj
        (d.atPlace v) := by
  rw [d.projectedClass_eq v]
  apply congrArg (Rigid.RigidH1.mk (W v))
  apply Subtype.ext
  apply Subtype.ext
  exact funext fun w => Subtype.ext ((hκ _).trans (d.projectedCocycle_apply v w))

end CoverDiagram.ReferenceLift
end Langlands.Endoscopy.Rigid.Global
