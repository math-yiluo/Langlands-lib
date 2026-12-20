import Langlands.Endoscopy.Weighted.TwistedEllipticDescent
import Langlands.Endoscopy.Weighted.PinnedEllipticDescentProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Twisted fixed centres and common elliptic descent -/

namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory GroupScheme Nonstandard

universe u v
variable {k Γ : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
  {D K B : BasedDatum.{0,0,0}} {π : UnramifiedQuotient k Γ}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed immersion of the pinned maximal torus separates its cocharacters. -/
theorem UnramifiedPinning.oneParameter_injective {ρ : StarAction Γ D}
    (a : UnramifiedPinning π D ρ) : Function.Injective a.oneParameter := by
  cases a with
  | ofPin d ρ h =>
    let p := d.pin.toSplitPinning
    have : Mono p.inclusion := (Grp.forget _).mono_of_mono_map p.isMaximalTorus.2.1.mono_overHom
    intro y z hyz
    change CommGroupScheme.groupHom y ≫ p.inclusion = CommGroupScheme.groupHom z ≫ p.inclusion at hyz
    exact congrArg Additive.ofMul ((cancel_mono p.inclusion).mp hyz)

namespace EllipticRootFamily.Pinnings
variable {S : EllipticRootBase D K B Γ E} {F : EllipticRootFamily S} {p : F.Pinnings π}

/-- The ambient placement uses the original cocharacter lattice without a quotient. -/
theorem cocharG_injective (p : F.Pinnings π) : Function.Injective p.cocharG := by
  have hi : Function.Injective S.P.G.placement.characters := by
    rw [p.ambient]
    exact Function.injective_id
  exact p.twisted.G.oneParameter_injective.comp hi

/-- The corrected action on the Levi cocharacters tests fixedness on the dual torus. -/
theorem Hyperspecial.mem_twistFixed_iff {X : Type v} (H : p.Hyperspecial X) (t : DualTorus D) :
    t ∈ twistFixed D S.P.θ ↔ H.Invariant t := by
  change dualAction D S.P.θ.val t = t ↔ _
  unfold Invariant
  dsimp only
  simp only [H.levi, H.twist, p.cocharG_injective.eq_iff, forall_eq', diagramTwist]
  constructor
  · intro ht y
    have h := DFunLike.congr_fun ht (Multiplicative.ofAdd (S.P.θ.val.coweightEquiv.symm y))
    rwa [dualAction_apply, LinearEquiv.apply_symm_apply] at h
  · intro ht
    refine MonoidHom.ext fun y => ?_
    have h := ht (S.P.θ.val.coweightEquiv y.toAdd)
    rw [LinearEquiv.symm_apply_apply] at h
    exact h

end EllipticRootFamily.Pinnings

/-- Common elliptic descent with both original fixed centres expressed using
    the pinned correction of the hyperspecial origin. -/
theorem twistedEllipticDescent (k Γ : Type) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
    (D K B : BasedDatum.{0,0,0}) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type v) :
    TwistedEllipticDescentStatement k Γ D K B E X := by
  intro π S F p H Q hQ
  let : CharZero k := H.model.charZero
  obtain ⟨d⟩ := pinnedEllipticDescent k Γ D K B E π S F p Q hQ
  refine ⟨⟨d⟩, p.cocharG_injective, H.mem_twistFixed_iff, ?_, ?_⟩
  · intro t
    rw [d.centers.twisted.1, Subgroup.mem_inf, H.mem_twistFixed_iff]
  · intro t
    rw [d.centers.twisted.2.1, Subgroup.mem_inf, H.mem_twistFixed_iff]

end Langlands.Endoscopy.Weighted
