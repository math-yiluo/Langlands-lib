import Langlands.Representation.Archimedean.RealSmoothComparisonExtension
import Langlands.Representation.Archimedean.SmoothRangeFactorization
import Langlands.Representation.Archimedean.StandardQuotientDensity

/-! # Closed range from smooth comparison on the algebraic image -/

noncomputable section

open Set Topology
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV uE uF

variable {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

local notation "I" => matrixModel ℝ n
local notation "G" => Langlands.GeneralLinear n ℝ
local notation "K" => Matrix.unitaryGroup (Fin n) ℝ
local notation "L" => ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ
local notation:max "D" R:max => DerivativeSmoothVectors I R
local notation:max "KF" R:max => smoothKFinite ℝ n R

variable {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
  {R : Langlands.GeneralLinear n ℝ →* (E →L[ℂ] E)} {S : Langlands.GeneralLinear n ℝ →* (F →L[ℂ] F)}

/-- Intertwining the real directions implies intertwining the complexified Lie action. -/
theorem gkLie_map_of_one_tmul {U : Type*} [AddCommGroup U] [Module ℂ U]
    {ψ : L →ₗ⁅ℂ⁆ Module.End ℂ U} (a : V →ₗ[ℂ] U)
    (h : ∀ (X : Matrix (Fin n) (Fin n) ℝ) v, a (π (1 ⊗ₜ X) v) = ψ (1 ⊗ₜ X) (a v)) :
    ∀ X v, a (π X v) = ψ X (a v) := by
  intro X v
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    have he : (c ⊗ₜ[ℝ] X : L) = c • (1 ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [he, map_smul, LinearMap.smul_apply, h]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

open RealSmoothCompactFiniteMap in
omit [CompleteSpace E] [CompleteSpace F] in
/-- The compact-finite restriction also intertwines every complex Lie direction. -/
theorem realSmoothCompactFiniteMap_lie
    (hR : IsContinuousRepresentation R) (hS : IsContinuousRepresentation S)
    (T : D R →L[ℂ] D S) (hTG : ∀ g v, T (representation I R g v) = representation I S g (T v)) :
    ∀ X v, compactFiniteMap T (fun k x => hTG (Unitary.toUnits k) x) (RealSmoothGK.lieAction n R hR X v) =
      RealSmoothGK.lieAction n S hS X (compactFiniteMap T (fun k x => hTG (Unitary.toUnits k) x) v) := by
  apply gkLie_map_of_one_tmul
  intro X x
  apply Subtype.ext
  rw [RealSmoothGK.lieAction_one_tmul]
  exact (isSmoothGKIntertwiner_compactFiniteMap T (fun k v => hTG (Unitary.toUnits k) v) hR hS hTG).2 X x

open RealSmoothCompactFiniteMap in
/-- A closed smooth range contains exactly the compact-finite images of its
source among the compact-finite vectors of the target. -/
theorem realSmoothCompactFiniteLift_of_closedRange
    (hR : IsContinuousRepresentation R) (hS : IsContinuousRepresentation S)
    (T : D R →L[ℂ] D S) (hTG : ∀ g v, T (representation I R g v) = representation I S g (T v))
    (hC : IsClosed (Set.range T)) :
    ∀ y ∈ KF S, y ∈ Set.range T → ∃ x ∈ KF R, T x = y := by
  obtain ⟨R₀, S₀, hR₀, hS₀, Q, J, B, hQs, _, hJi, _, _, hQG, hJG, hBG, hB, _, _, hclosed⟩ :=
    smoothRangeFactorization R S hR hS T hTG
  let A := B.comp Q
  have hAG (g : G) (x : D R) : A (representation I R g x) = representation I S₀ g (A x) := by
    change B (Q (representation I R g x)) = representation I S₀ g (B (Q x))
    rw [hQG, hBG]
  intro y hy hyt
  obtain ⟨x, rfl⟩ := hyt
  have hx : A x ∈ KF S₀ :=
    (mem_compactFinite_iff_of_injective J (fun k v => hJG (Unitary.toUnits k) v) hJi.injective _).mp
      ((hB x).symm ▸ hy)
  obtain ⟨z, hz, hze⟩ := realSmoothCompactFiniteLifting n _ _ R S₀ A hR hS₀
    ((hclosed.mp hC).comp hQs) (fun k v => hAG (Unitary.toUnits k) v) (A x) hx
  exact ⟨z, hz, (hB z).symm.trans ((congrArg J hze).trans (hB x))⟩

/-- A dense smooth equivariant map from a realization of an admissible
Harish-Chandra module is onto on compact-finite vectors. -/
theorem realSmoothCompactFiniteOnto_of_denseRange
    (hGK : IsRealGKModule n ρ π) (hadm : IsAdmissibleGKModule ρ)
    (hR : IsContinuousRepresentation R) (hS : IsContinuousRepresentation S)
    (a : V →ₗ[ℂ] D R) (har : a.range = KF R) (ha : IsSmoothGKIntertwiner ℝ n R ρ π a)
    (B : D R →L[ℂ] D S) (hBG : ∀ g v, B (representation I R g v) = representation I S g (B v))
    (hBd : DenseRange B) : ∀ y ∈ KF S, ∃ x ∈ KF R, B x = y := by
  let b := B.toLinearMap.comp a
  have hb : IsSmoothGKIntertwiner ℝ n S ρ π b := by
    constructor
    · intro k x
      change B (a (ρ k x)) = representation I S (Unitary.toUnits k) (B (a x))
      rw [ha.1, hBG]
    · intro X x
      change B (a (π (1 ⊗ₜ X) x)) = operator I S X (B (a x))
      rw [ha.2, smoothUnitsIntertwinerLie (Matrix (Fin n) (Fin n) ℝ) E F R S hR hS B hBG]
  have hB (y : D S) : y ∈ closure (b.range : Set (D S)) := by
    apply closure_minimal (t := closure (b.range : Set (D S))) _ isClosed_closure (hBd y)
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure (KF R : Set (D R)) :=
      (realSmoothCompactFiniteDensity n E R hR).closure_eq.symm ▸ mem_univ x
    apply closure_minimal (t := B ⁻¹' closure (b.range : Set (D S))) _
      (isClosed_closure.preimage B.continuous) hx
    intro x hx
    obtain ⟨v, rfl⟩ : x ∈ a.range := har.symm ▸ hx
    exact subset_closure (b.mem_range_self v)
  let p := derivativeCLM I S []
  have hp (y : D S) : p y ∈ ((p.toLinearMap.comp b).range.topologicalClosure : Submodule ℂ F) := by
    apply closure_minimal (t := p ⁻¹' ((p.toLinearMap.comp b).range.topologicalClosure : Set F)) _
      ((Submodule.isClosed_topologicalClosure _).preimage p.continuous) (hB y)
    rintro _ ⟨v, rfl⟩
    exact Submodule.le_topologicalClosure _ ((p.toLinearMap.comp b).mem_range_self v)
  intro y hy
  have hmem := (realSmoothGKCompactClosure n V ρ π F S b hGK hadm hS hb).symm ▸
    (show y ∈ KF S ⊓ ((p.toLinearMap.comp b).range.topologicalClosure).comap p.toLinearMap from ⟨hy, hp y⟩)
  obtain ⟨v, hv⟩ : y ∈ b.range := hmem
  exact ⟨a v, har ▸ a.mem_range_self v, hv⟩

/-- The range of a continuous equivariant smooth map is closed if the algebraic
quotient by its compact-finite kernel has smooth comparison. -/
def RealSmoothClosedRangeComparisonStatement : Prop :=
  have := ‹CompleteSpace E›;
  have := ‹CompleteSpace F›;
  IsRealGKModule n ρ π → IsAdmissibleGKModule ρ →
  IsContinuousRepresentation R → IsContinuousRepresentation S →
  ∀ (e : V →ₗ[ℂ] D R), e.range = KF R → IsSmoothGKIntertwiner ℝ n R ρ π e →
    ∀ (T : D R →L[ℂ] D S),
      (∀ g v, T (representation I R g v) = representation I S g (T v)) →
      ∀ (W : Submodule ℂ V) (hW : IsGKSubmodule ρ π W), (∀ v, T (e v) = 0 ↔ v ∈ W) →
        RealSmoothComparison.{uV, uE, uF} (ρ.quotient W hW.1) (RealLeviDuality.quotLie π W hW.2) →
        IsClosed (Set.range T)

set_option maxHeartbeats 1200000 in
theorem realSmoothClosedRangeComparison :
    RealSmoothClosedRangeComparisonStatement (ρ := ρ) (π := π) (R := R) (S := S) := by
  intro hGK hadm hR hS e heR he T hTG W hW hTK hcomp
  obtain ⟨R₀, S₀, hR₀, hS₀, Q, J, B, hQs, _, _, hQK, _, hQG, _, hBG, _, hBi, hBd, hclosed⟩ :=
    smoothRangeFactorization R S hR hS T hTG
  have hQe (v : V) : Q (e v) = 0 ↔ v ∈ W := by
    change e v ∈ Q.toLinearMap.ker ↔ v ∈ W
    rw [hQK]
    exact hTK v
  obtain ⟨q, hqi, hqr, hq⟩ := realSmoothQuotientRealization hR hR₀ e he heR W hW Q hQs hQG hQe
  let p := compactQuotientProjection ρ W hW.1
  have hGKQ := hGK.of_surjective p W.mkQ_surjective
    (ψ := RealLeviDuality.quotLie π W hW.2) (fun _ _ => rfl)
  have hadmQ := hadm.of_surjective hGK.1 hGK.2.1 p W.mkQ_surjective
  exact hclosed.mpr (hcomp _ _ _ _ hR₀ hS₀ q hqi hqr hq B hBi hBG
    (realSmoothCompactFiniteOnto_of_denseRange hGKQ hadmQ hR₀ hS₀ q hqr hq B hBG hBd))

end Langlands.Archimedean
