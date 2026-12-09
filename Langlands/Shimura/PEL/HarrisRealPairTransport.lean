import Langlands.Shimura.PEL.HarrisAutomorphicMultiplicity

/-! # Transport of a Harris real representation along the pair -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField Langlands.Archimedean _root_.Algebra
open scoped Matrix
open scoped TensorProduct

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A E' F' A' : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Field E'] [NumberField E'] [IsTotallyReal E']
  [Field F'] [NumberField F'] [IsTotallyComplex F']
  [Algebra E' F'] [IsQuadraticExtension E' F']
  [Ring A'] [Algebra E' A'] [Algebra F' A'] [IsScalarTower E' F' A']
  [Algebra ℚ A'] [IsScalarTower ℚ E' A']
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n} {D' : CentralSimpleUnitaryData E' F' A' n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {Φ' : (E' →+* ℝ) → (F' →+* ℂ)} {C' : HarrisSignatureCharts D'.toSecondKindInvolution n Φ'}

/-- An isomorphism of the real groups and their differentiated Harris pair data. -/
structure RealPairEquiv (D : CentralSimpleUnitaryData E F A n)
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (D' : CentralSimpleUnitaryData E' F' A' n)
    (C' : HarrisSignatureCharts D'.toSecondKindInvolution n Φ') where
  points : D.rationalInvolution.Points ℝ ≃ₜ* D'.rationalInvolution.Points ℝ
  compact : D.archimedeanCentralizer C ≃ₜ* D'.archimedeanCentralizer C'
  realLie : D.realLieAlgebra ≃ₗ⁅ℝ⁆ D'.realLieAlgebra
  complexLie : D.complexLieAlgebra ≃ₗ⁅ℂ⁆ D'.complexLieAlgebra
  compact_val (k : D.archimedeanCentralizer C) : (compact k).val = points k.val
  complexLie_real (X : D.realLieAlgebra) : complexLie ((1 : ℂ) ⊗ₜ X) = (1 : ℂ) ⊗ₜ realLie X
  exponential (X : D.realLieAlgebra) : points (D.pointsExp C X) = D'.pointsExp C' (realLie X)
  adjoint (k : D.archimedeanCentralizer C) (X : D.complexLieAlgebra) :
    complexLie ((D.archimedeanPair C).ad k X) = (D'.archimedeanPair C').ad (compact k) (complexLie X)
  tangent (γ : ℝ → D.archimedeanCentralizer C) (X : D.complexLieAlgebra) :
    D'.archimedeanTangent C' (compact ∘ γ) (complexLie X) ↔ D.archimedeanTangent C γ X

namespace RealPairEquiv

variable (e : RealPairEquiv D C D' C')

/-- Reverse an isomorphism of differentiation data. -/
def symm : RealPairEquiv D' C' D C where
  points := e.points.symm
  compact := e.compact.symm
  realLie := e.realLie.symm
  complexLie := e.complexLie.symm
  compact_val k := e.points.injective (by rw [← e.compact_val, e.compact.apply_symm_apply,
    e.points.apply_symm_apply])
  complexLie_real X := e.complexLie.injective (by
    change e.complexLie (e.complexLie.symm ((1 : ℂ) ⊗ₜ X)) =
      e.complexLie ((1 : ℂ) ⊗ₜ e.realLie.symm X)
    rw [e.complexLie.apply_symm_apply, e.complexLie_real, e.realLie.apply_symm_apply])
  exponential X := e.points.injective (by
    rw [e.points.apply_symm_apply, e.exponential, e.realLie.apply_symm_apply])
  adjoint k X := e.complexLie.injective (by
    change e.complexLie (e.complexLie.symm ((D'.archimedeanPair C').ad k X)) =
      e.complexLie ((D.archimedeanPair C).ad (e.compact.symm k) (e.complexLie.symm X))
    rw [e.complexLie.apply_symm_apply, e.adjoint, e.compact.apply_symm_apply,
      e.complexLie.apply_symm_apply])
  tangent γ X := by
    have h := (e.tangent (e.compact.symm ∘ γ) (e.complexLie.symm X)).symm
    simpa only [Function.comp_def, e.compact.apply_symm_apply, e.complexLie.apply_symm_apply] using h

variable (P : RealRepresentation D' C')

private abbrev pulledAction : D.rationalInvolution.Points ℝ →* (P.Space →L[ℂ] P.Space) :=
  P.action.comp e.points.toMonoidHom

private abbrev pulledCompact : Representation ℂ (D.archimedeanCentralizer C) P.Space :=
  (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (e.pulledAction P)).comp
    (Subgroup.subtype (D.archimedeanCentralizer C))

private abbrev pulledFinite := (FiniteVectors.subrepresentation (e.pulledCompact P)).toSubmodule

private theorem pulledCompact_apply (k : D.archimedeanCentralizer C) (x : P.Space) :
    e.pulledCompact P k x = P.action (e.compact k).val x := by
  change P.action (e.points k.val) x = _
  rw [e.compact_val]

private theorem pulledFinite_eq : e.pulledFinite P = P.finitePart.toSubmodule := by
  ext x
  change Module.Finite ℂ (Submodule.span ℂ (Set.range fun k => e.pulledCompact P k x)) ↔
    Module.Finite ℂ (Submodule.span ℂ
      (Set.range fun k : D'.archimedeanCentralizer C' => P.action k.val x))
  have hrange : (Set.range fun k => e.pulledCompact P k x) =
      Set.range fun k : D'.archimedeanCentralizer C' => P.action k.val x := by
    simp only [pulledCompact_apply]
    exact e.compact.surjective.range_comp (fun k : D'.archimedeanCentralizer C' => P.action k.val x)
  rw [hrange]

private def pulledFiniteEquiv : e.pulledFinite P ≃ₗ[ℂ] P.finitePart.toSubmodule :=
  LinearEquiv.ofEq _ _ (e.pulledFinite_eq P)

private theorem pulledFiniteEquiv_compact (k : D.archimedeanCentralizer C) (x : e.pulledFinite P) :
    e.pulledFiniteEquiv P ((FiniteVectors.subrepresentation (e.pulledCompact P)).toRepresentation k x) =
      P.compactAction (e.compact k) (e.pulledFiniteEquiv P x) :=
  Subtype.ext (e.pulledCompact_apply P k x)

private def pulledLie : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (e.pulledFinite P) :=
  ((e.pulledFiniteEquiv P).symm.conjAlgEquiv ℂ).toAlgHom.toLieHom.comp
    (P.lie.comp e.complexLie.toLieHom)

private theorem pulledFiniteEquiv_lie (X : D.complexLieAlgebra) (x : e.pulledFinite P) :
    e.pulledFiniteEquiv P (e.pulledLie P X x) =
      P.lie (e.complexLie X) (e.pulledFiniteEquiv P x) :=
  (e.pulledFiniteEquiv P).apply_symm_apply _

private theorem pulledAction_admissible :
    Langlands.Archimedean.IsAdmissible (e.pulledAction P) (D.archimedeanCentralizer C) := by
  intro d τ hτ
  let τ' := τ.comp e.compact.symm.toMonoidHom
  suffices heq : Langlands.Archimedean.intertwiners (e.pulledAction P) (D.archimedeanCentralizer C) d τ =
      Langlands.Archimedean.intertwiners P.action (D'.archimedeanCentralizer C') d τ' by
    rw [heq]
    exact P.admissible d τ' (hτ.comp e.compact.symm.continuous)
  ext T
  change (∀ k : D.archimedeanCentralizer C, ∀ x, T (τ k *ᵥ x) =
    P.action (e.points k.val) (T x)) ↔
      ∀ k : D'.archimedeanCentralizer C', ∀ x, T (τ (e.compact.symm k) *ᵥ x) =
        P.action k.val (T x)
  constructor
  · intro h k x
    simpa only [← e.compact_val, e.compact.apply_symm_apply] using h (e.compact.symm k) x
  · intro h k x
    simpa only [e.compact.symm_apply_apply, e.compact_val] using h (e.compact k) x

private theorem pulled_isGKModule :
    (D.archimedeanPair C).IsGKModule
      (FiniteVectors.subrepresentation (e.pulledCompact P)).toRepresentation (e.pulledLie P) := by
  let b := e.pulledFiniteEquiv P
  let ρ := (FiniteVectors.subrepresentation (e.pulledCompact P)).toRepresentation
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hs : FiniteVectors.orbitSpan P.compactAction (b x) =
        (FiniteVectors.orbitSpan ρ x).map b.toLinearMap := by
      rw [FiniteVectors.orbitSpan, FiniteVectors.orbitSpan, Submodule.map_span]
      congr 1
      rw [← Set.range_comp']
      calc
        _ = Set.range ((fun k => P.compactAction k (b x)) ∘ e.compact) :=
          (e.compact.surjective.range_comp _).symm
        _ = _ := congrArg Set.range (funext fun k => (e.pulledFiniteEquiv_compact P k x).symm)
    have hf := P.isGKModule.1 (b x)
    unfold FiniteVectors.IsFiniteVector at hf ⊢
    rw [hs] at hf
    exact Module.Finite.of_injective
      ((b.toLinearMap.domRestrict (FiniteVectors.orbitSpan ρ x)).codRestrict _
        (fun v => Submodule.mem_map_of_mem (f := b.toLinearMap) v.property))
      (fun x y h => Subtype.ext (b.injective (congrArg Subtype.val h)))
  · intro x ℓ
    have h := (P.isGKModule.2.1 (b x) (ℓ.comp b.symm.toLinearMap)).comp e.compact.continuous
    refine h.congr fun k => ?_
    change ℓ (b.symm (P.compactAction (e.compact k) (b x))) = ℓ (ρ k x)
    rw [← e.pulledFiniteEquiv_compact P]
    exact congrArg ℓ (b.symm_apply_apply _)
  · intro γ X hγ x ℓ
    have h := P.isGKModule.2.2.1 (e.compact ∘ γ) (e.complexLie X) ((e.tangent γ X).2 hγ)
      (b x) (ℓ.comp b.symm.toLinearMap)
    convert h using 1
    · funext t
      change ℓ (ρ (γ t) x) = ℓ (b.symm (P.compactAction (e.compact (γ t)) (b x)))
      rw [← e.pulledFiniteEquiv_compact P]
      exact congrArg ℓ (b.symm_apply_apply _).symm
    · change ℓ (e.pulledLie P X x) = ℓ (b.symm (P.lie (e.complexLie X) (b x)))
      rw [← e.pulledFiniteEquiv_lie P]
      exact congrArg ℓ (b.symm_apply_apply _).symm
  · intro k X x
    apply b.injective
    change e.pulledFiniteEquiv P (ρ k (e.pulledLie P X x)) =
      e.pulledFiniteEquiv P (e.pulledLie P ((D.archimedeanPair C).ad k X) (ρ k x))
    rw [e.pulledFiniteEquiv_compact, e.pulledFiniteEquiv_lie, e.pulledFiniteEquiv_lie,
      e.pulledFiniteEquiv_compact, e.adjoint]
    exact P.isGKModule.2.2.2 _ _ _

set_option maxHeartbeats 800000 in
/-- Pull back a real representation on the same Hilbert space, with the transported Lie action. -/
def pullback : RealRepresentation D C where
  Space := P.Space
  action := e.pulledAction P
  continuous_action := P.continuous_action.comp (e.points.continuous.prodMap continuous_id)
  irreducible := ⟨P.irreducible.1, fun W hW h => P.irreducible.2 W hW fun g x hx => by
    obtain ⟨k, rfl⟩ := e.points.surjective g
    exact h k x hx⟩
  admissible := e.pulledAction_admissible P
  lie := e.pulledLie P
  isGKModule := e.pulled_isGKModule P
  differentiates X x := by
    have h := P.differentiates (e.realLie X) (e.pulledFiniteEquiv P x)
    convert h using 1
    · funext t
      change P.action (e.points (D.pointsExp C (t • X))) _ = _
      rw [e.exponential, map_smul]
      rfl
    · have hL := congrArg Subtype.val (e.pulledFiniteEquiv_lie P ((1 : ℂ) ⊗ₜ X) x)
      rw [e.complexLie_real] at hL
      exact hL

theorem pullback_action (g : D.rationalInvolution.Points ℝ) :
    (e.pullback P).action g = P.action (e.points g) := rfl

/-- Under pullback the compact-finite submodule is identified by the identity on the space. -/
def finitePartEquiv : (e.pullback P).finitePart.toSubmodule ≃ₗ[ℂ] P.finitePart.toSubmodule :=
  e.pulledFiniteEquiv P

@[simp]
theorem finitePartEquiv_val (x : (e.pullback P).finitePart.toSubmodule) :
    (e.finitePartEquiv P x).val = x.val := rfl

theorem finitePartEquiv_compact (k : D.archimedeanCentralizer C) (x : (e.pullback P).finitePart.toSubmodule) :
    e.finitePartEquiv P ((e.pullback P).compactAction k x) =
      P.compactAction (e.compact k) (e.finitePartEquiv P x) :=
  e.pulledFiniteEquiv_compact P k x

theorem finitePartEquiv_lie (X : D.complexLieAlgebra) (x : (e.pullback P).finitePart.toSubmodule) :
    e.finitePartEquiv P ((e.pullback P).lie X x) = P.lie (e.complexLie X) (e.finitePartEquiv P x) :=
  e.pulledFiniteEquiv_lie P X x

end RealPairEquiv

end Langlands.Shimura.KottwitzReal
