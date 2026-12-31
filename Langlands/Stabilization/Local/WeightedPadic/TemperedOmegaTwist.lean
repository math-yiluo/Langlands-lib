import Langlands.Stabilization.Local.WeightedPadic.TemperedOmega
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.Representation.Unitary.Twist
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTwist
import Langlands.Representation.Twist.UnitaryModCenterProof

/-! # Imaginary twists of rational tempered pairs -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

/-- Untwist the subquotient diagram, then twist its irreducible quotient back. -/
theorem TemperedConstituents.twist {π : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)}
    (h : TemperedConstituents M π) (χ : rationalPoints M.G →* ℂˣ)
    (ho : IsOpen (χ.ker : Set (rationalPoints M.G))) (hu : ∀ g, ‖(χ g : ℂ)‖ = 1) :
    TemperedConstituents M (π.twist χ ho) := by
  let : MeasurableSpace (rationalPoints M.G ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints M.G ⧸ Subgroup.center _) := ⟨rfl⟩
  intro B D i p hi hp hD
  have ho' : IsOpen ((χ⁻¹).ker : Set (rationalPoints M.G)) := by
    rw [show (χ⁻¹).ker = χ.ker by ext; simp]
    exact ho
  let j := (equivOfRepresentationEq (twist_inv_twist χ π.representation)).toIntertwiningMap.comp
    (twistIntertwining χ⁻¹ i)
  have ht := h (B.twist χ⁻¹ ho') (D.twist χ⁻¹ ho') j (twistIntertwining χ⁻¹ p) hi hp
    ((isIrreducible_twist_iff χ⁻¹ D.representation).mpr hD)
  have ht' := isTemperedModCenter_unitaryTwist χ ho hu Measure.haar ht
  rw [SmoothRep.twist_representation, twist_twist_inv] at ht'
  exact ht'

namespace TemperedOmega

/-- Twist the action by an invariant smooth unitary character, keeping the origin operator. -/
def unitaryTwist (τ : TemperedOmega.{u} M) (χ : rationalPoints M.G →* ℂˣ)
    (ho : IsOpen (χ.ker : Set (rationalPoints M.G))) (hu : ∀ g, ‖(χ g : ℂ)‖ = 1)
    (hθ : ∀ g, χ (rationalPoints.mapEquiv M.α g) = χ g) : TemperedOmega.{u} M where
  π := τ.π.twist χ ho
  admissible := (SmoothRep.isAdmissible_twist_iff χ ho τ.π).mpr τ.admissible
  length := (finiteLength_twist_iff χ τ.π.representation).mpr τ.length
  A := τ.A
  intertwines g v := by
    change (χ (rationalPoints.mapEquiv M.α g) : ℂ) • τ.π.representation
        (rationalPoints.mapEquiv M.α g) (τ.A v) =
      (M.D.ω g : ℂ) • τ.A ((χ g : ℂ) • τ.π.representation g v)
    rw [hθ, τ.intertwines, map_smul, smul_comm]
  unitary := by
    obtain ⟨b, hb⟩ := τ.unitary
    exact ⟨b.twist χ hu, hb⟩
  tempered := τ.tempered.twist χ ho hu

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (e : Weighted.HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M) (ν : RealTorus Λ)

/-- The tempered pair at imaginary parameter `ν` for the given height coordinates. -/
def imaginaryTwist : TemperedOmega.{u} M :=
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  τ.unitaryTwist (heightCharacter D.linear ν)
    (D.loc {x | Units.mk0 (phase x ν) (Complex.exp_ne_zero _) = 1})
    (fun _ => Complex.norm_exp_ofReal_mul_I _) (by
      intro g
      apply Units.ext
      change phase (e ((Weighted.twistedHeight M.α).linear
        (Additive.ofMul (rationalPoints.map M.α.hom g)))) ν =
        phase (e ((Weighted.twistedHeight M.α).linear (Additive.ofMul g))) ν
      have h := Weighted.twistedHeight_auto M.α g
      simp only [HeightChart.height, Weighted.twistedHeight, zero_add] at h
      exact congrArg (fun x => phase (e x) ν) h)

theorem imaginaryTwist_apply (g : rationalPoints M.G) (v : τ.π) :
    (τ.imaginaryTwist e ν).π.representation g v =
      phase (e ((Weighted.twistedHeight M.α).height g)) ν • τ.π.representation g v := by
  change phase (e ((Weighted.twistedHeight M.α).linear (Additive.ofMul g))) ν • τ.π.representation g v = _
  simp only [HeightChart.height, Weighted.twistedHeight, zero_add]

theorem imaginaryTwist_irreducible (h : τ.π.IsIrreducible) :
    (τ.imaginaryTwist e ν).π.IsIrreducible :=
  (isIrreducible_twist_iff (heightCharacter (heightCoordinates
    (Weighted.twistedHeight M.α) e 0).linear ν) τ.π.representation).mpr h

theorem trace_imaginaryTwist : (τ.imaginaryTwist e ν).trace = τ.traceAt e ν := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  have ho : phase D.origin ν = 1 := by
    change phase (0 + e 0) ν = 1
    simp [phase]
  unfold traceAt imaginaryTrace
  dsimp only
  rw [ho, one_smul]
  rfl

end TemperedOmega
end Langlands.Stabilization.Local.WeightedPadic
