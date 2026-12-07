import Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs
import Langlands.Shimura.PEL.HarrisKottwitzCompactTransport
import Langlands.Shimura.PEL.HarrisKottwitzExponentialTransport
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRestriction
import Langlands.Shimura.Unitary.HarrisUnitaryAnalyticIrreducibility

/-!
# Irreducibility of the `K_∞`-finite vectors of Harris real representations

Under the Harris rank alternative (`3 ≤ n` or a real place other than the distinguished one),
the `K_∞`-finite vectors of an irreducible admissible Hilbert representation of the real
similitude group `GG(ℝ)` with a central character form an irreducible `(𝔤_ℂ, K_∞)`-module
(Harish-Chandra). The proof transports the representation along the norm-one matrix chart to the
matrix unitary group, with the real places indexed by `Fin m`, and applies
`harrisUnitary_mem_of_isFiniteVector` there. See `HarrisRealFinitePartIrreducibility.md`.
-/

noncomputable section

open NumberField Algebra
open scoped TensorProduct Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 128
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution Langlands.Archimedean FiniteVectors

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

section CentralCharacter

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The central character of a continuous representation on a nonzero normed space is
continuous: it is read off from a matrix coefficient at a nonzero vector. -/
theorem continuous_of_hasCentralCharacter [Nontrivial V] (π : σ.Points ℝ →* (V →L[ℂ] V))
    (hπ : IsContinuousRepresentation π) {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter σ (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π) χ) :
    Continuous χ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨l, -, hl⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
  have hlx : l x ≠ 0 := by
    rw [hl]
    simpa using hx
  have hval : Continuous fun z : Subgroup.center (σ.Points ℝ) => (χ z : ℂ) := by
    have hc : Continuous fun z : Subgroup.center (σ.Points ℝ) => l (π z.val x) / l x :=
      (l.continuous.comp (hπ.comp (continuous_subtype_val.prodMk continuous_const))).div_const _
    refine hc.congr fun z => ?_
    have h := hχ z x
    change π z.val x = (χ z : ℂ) • x at h
    rw [h, map_smul, smul_eq_mul, mul_div_assoc, div_self hlx, mul_one]
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  simp only [Units.val_inv_eq_inv_val]
  exact hval.inv₀ fun z => (χ z).ne_zero

end CentralCharacter

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

section Transport

open scoped Classical

variable {J : Type} (e : (E →+* ℝ) ≃ J)
  {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "σ" => D.rationalInvolution
local notation "σR" => (σ).baseChange ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K" => D.archimedeanCentralizer C
local notation "U" => HarrisUnitaryGroup n J (e C.distinguished)
local notation "Ku" => harrisUnitaryCompact n J (e C.distinguished)
local notation "MJ" => (J → Matrix (Fin n) (Fin n) ℂ)

/-- Admissibility of the transported action of the real similitude group for `K_∞` gives
admissibility of the unitary action for the compact unitary subgroup: a continuous matrix
representation `τ` of the compact unitary subgroup lifts to `K_∞` twisted by the positive scalar
character, and every intertwiner for `τ` is one for the lift. -/
theorem isAdmissible_of_transportNormOneAction
    (hn : 0 < n) (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ))
    (χ : Subgroup.center G →* ℂˣ) (hχ : Continuous χ) (π : U →* (V →L[ℂ] V))
    (h : Langlands.Archimedean.IsAdmissible
      (transportNormOneAction σ (harrisReindexedNormOneChart D C e hpos) χ π) K) :
    Langlands.Archimedean.IsAdmissible π Ku := by
  let : Module.Finite ℚ A := D.finite_rat
  intro m τ hτ
  let ψ := positiveScalarCharacter σ χ
  let p := harrisReindexedCompactProjection D C e hn
  let τ' : K →* Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun k => (ψ (harrisCompactScalar D C k) : ℂ) • τ (p k)
      map_one' := by simp
      map_mul' := fun _ _ => by simp only [_root_.map_mul, Units.val_mul, smul_mul_smul_comm] }
  have hτ' : Continuous τ' :=
    (Units.continuous_val.comp ((continuous_positiveScalarCharacter σ hχ).comp
      (continuous_harrisCompactScalar D C))).smul
      (hτ.comp ((harrisUnitaryCompactPlaceReindex e).continuous.comp
        (continuous_harrisCompactProjection D C hn)))
  have := h m τ' hτ'
  have hle : intertwiners π Ku m τ ≤
      intertwiners (transportNormOneAction σ (harrisReindexedNormOneChart D C e hpos) χ π)
        K m τ' := by
    intro T hT k x
    change T (((ψ (harrisCompactScalar D C k) : ℂ) • τ (p k)) *ᵥ x) = _
    rw [Matrix.smul_mulVec, map_smul, hT, transportNormOneAction_apply_compact D C e hn hpos χ π k]
    rfl
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

/-- The action of the matrix unitary group, with the real places indexed by `J`, obtained from
an action of the real similitude group through the inverse of the norm-one chart. -/
def harrisReindexedNormOneAction (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ))
    (π : G →* (V →L[ℂ] V)) : U →* (V →L[ℂ] V) :=
  π.comp ((normOne σ).subtype.comp (harrisReindexedNormOneChart D C e hpos).symm.toMonoidHom)

theorem isContinuousRepresentation_harrisReindexedNormOneAction
    (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ)) {π : G →* (V →L[ℂ] V)}
    (hπ : IsContinuousRepresentation π) :
    IsContinuousRepresentation (harrisReindexedNormOneAction D C e hpos π) := by
  unfold IsContinuousRepresentation at hπ ⊢
  exact hπ.comp ((continuous_subtype_val.comp
    (harrisReindexedNormOneChart D C e hpos).symm.continuous).prodMap continuous_id)

/-- An action of the real similitude group with a central character is the transport of its
pullback to the matrix unitary group. -/
theorem transportNormOneAction_harrisReindexedNormOneAction
    (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ)) (π : G →* (V →L[ℂ] V))
    {χ : Subgroup.center G →* ℂˣ}
    (hχ : HasCentralCharacter σ (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π) χ) :
    transportNormOneAction σ (harrisReindexedNormOneChart D C e hpos) χ
      (harrisReindexedNormOneAction D C e hpos π) = π := by
  have h : (harrisReindexedNormOneAction D C e hpos π).comp
      (harrisReindexedNormOneChart D C e hpos).toMonoidHom = π.comp (normOne σ).subtype := by
    ext g x
    change π ((harrisReindexedNormOneChart D C e hpos).symm
      (harrisReindexedNormOneChart D C e hpos g)).val x = π g.val x
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [transportNormOneAction, h]
  exact extendNormOneAction_eq σ π hχ

/-- Every one-parameter subgroup of the matrix unitary group is the image under the norm-one
chart of a one-parameter subgroup `t ↦ exp(tX)` of the real similitude group. -/
theorem exists_pointsExp_eq_harrisUnitaryExp [Fintype J]
    (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ))
    (Y : HarrisUnitaryLieModel n J (e C.distinguished)) :
    ∃ X : D.realLieAlgebra, ∀ t : ℝ,
      ((harrisReindexedNormOneChart D C e hpos).symm
        (harrisUnitaryExp n J (e C.distinguished) (t • Y)) : G) = D.pointsExp C (t • X) := by
  have hYσ := (mem_harrisUnitaryLieModel_iff (n := n) (d := e C.distinguished)).1 Y.property
  let Y₀ : HarrisUnitaryLieAlgebra n (E →+* ℝ) :=
    HarrisUnitaryLieAlgebra.mk fun i => (Y : MJ) (e i)
  have hY₀ : Y₀ ∈ harrisUnitaryRealForm n (E →+* ℝ) C.distinguished := by
    apply (harrisUnitaryLiePlaceReindex_mem_realForm_iff e Y₀).1
    have hre : harrisUnitaryLiePlaceReindex e Y₀ = HarrisUnitaryLieAlgebra.mk (Y : MJ) :=
      HarrisUnitaryLieAlgebra.ext (funext fun j => by
        change (Y : MJ) (e (e.symm j)) = (Y : MJ) j
        rw [Equiv.apply_symm_apply])
    rw [hre]
    change (Y : MJ) + harrisArchimedeanInvolution n J (e C.distinguished) (Y : MJ) = 0
    rw [hYσ, add_neg_cancel]
  obtain ⟨X₀, hX₀⟩ := exists_harrisNormOneLieDirection_eq D C Y₀ hY₀
  refine ⟨X₀.val, fun t => ?_⟩
  have hp : (σR).unitaryLieProjection D.injective_algebraMap_real X₀.val = X₀ := by
    apply Subtype.ext
    rw [coe_unitaryLieProjection]
    have hν : (σR).lieMultiplier D.injective_algebraMap_real X₀.val = 0 := X₀.property
    rw [hν, map_zero, sub_zero]
  have hc := harrisReindexedNormOneChart_pointsExp D C e hpos X₀.val t
  rw [hp] at hc
  have hE : harrisUnitaryExp n J (e C.distinguished) (t • Y) =
      harrisUnitaryExpCurve (harrisReindexedUnitaryLieProjection D C e ((1 : ℂ) ⊗ₜ[ℝ] X₀.val))
        (harrisReindexedUnitaryLieProjection_tmul_mem_realForm D C e X₀.val) t := by
    apply Subtype.ext
    apply Units.ext
    funext i
    change NormedSpace.exp (t • (Y : MJ)) i = NormedSpace.exp
      (t • (harrisReindexedUnitaryLieProjection D C e ((1 : ℂ) ⊗ₜ[ℝ] X₀.val)).matrices i)
    rw [harrisReindexedUnitaryLieProjection_tmul_matrices, hp]
    have hexp := NormedSpace.map_exp (Pi.evalRingHom (fun _ : J => Matrix (Fin n) (Fin n) ℂ) i)
      (continuous_apply i) (t • (Y : MJ))
    change NormedSpace.exp (t • (Y : MJ)) i = NormedSpace.exp ((t • (Y : MJ)) i) at hexp
    rw [hexp]
    have hm := congrArg (fun Z : HarrisUnitaryLieAlgebra n (E →+* ℝ) => Z.matrices (e.symm i)) hX₀
    change (D.realMatrixEquiv C) ((X₀.val : D.realLieAlgebra) : ℝ ⊗[ℚ] A) (e.symm i) =
      (Y : MJ) (e (e.symm i)) at hm
    rw [Equiv.apply_symm_apply] at hm
    change NormedSpace.exp (t • (Y : MJ) i) = NormedSpace.exp
      (t • (D.realMatrixEquiv C) ((X₀.val : D.realLieAlgebra) : ℝ ⊗[ℚ] A) (e.symm i))
    rw [hm]
  rw [hE, ← hc, ContinuousMulEquiv.symm_apply_apply]
  rfl

include e in
/-- The irreducibility of the `K_∞`-finite vectors, for any indexing `e : I ≃ J` of the real
places by a type in the lowest universe. -/
theorem isIrreducibleGKModule_of_placeEquiv [Fintype J]
    (hr : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (P : RealRepresentation.{u,v,w,h} D C)
    (hP : HasCentralCharacter D.rationalInvolution P.linearAction ω) :
    IsIrreducibleGKModule P.compactAction P.lie := by
  let : Module.Finite ℚ A := D.finite_rat
  have hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  have hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ) := fun g =>
    harrisMultiplier_pos D C hn hr g.val
  have hntriv : Nontrivial P.Space := P.irreducible.1
  let π := harrisReindexedNormOneAction D C e hpos P.action
  have hR : transportNormOneAction σ (harrisReindexedNormOneChart D C e hpos) ω π = P.action :=
    transportNormOneAction_harrisReindexedNormOneAction D C e hpos P.action hP
  have hπc : IsContinuousRepresentation π :=
    isContinuousRepresentation_harrisReindexedNormOneAction D C e hpos P.continuous_action
  have hirr : IsTopologicallyIrreducible π := by
    rw [← isTopologicallyIrreducible_transportNormOneAction_iff σ
      (harrisReindexedNormOneChart D C e hpos) ω π, hR]
    exact P.irreducible
  have hχ : Continuous ω := continuous_of_hasCentralCharacter σ P.action P.continuous_action hP
  have hadm : Langlands.Archimedean.IsAdmissible π (Ku) := by
    apply isAdmissible_of_transportNormOneAction D C e hn hpos ω hχ π
    rw [hR]
    exact P.admissible
  have horb (v : P.Space) :
      orbitSpan ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp P.action).comp
        (K).subtype) v =
      orbitSpan ((linearRepresentation π).comp
        (Ku).subtype) v := by
    have h := orbitSpan_transportNormOneAction D C e hn hpos ω π v
    rw [hR] at h
    exact h
  have hfin (v : P.Space) : v ∈ P.finitePart.toSubmodule ↔
      IsFiniteVector (normCompactRepresentation (Ku) π)
        v := by
    change Module.Finite ℂ (orbitSpan ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
      P.action).comp (K).subtype) v) ↔ Module.Finite ℂ (orbitSpan ((linearRepresentation π).comp
        (Ku).subtype) v)
    rw [horb]
  refine ⟨?_, fun W hWK hWL => ?_⟩
  · obtain ⟨x, hx, hx0⟩ := exists_isFiniteVector_ne_zero hπc
    exact ⟨⟨⟨x, (hfin x).2 hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  let W' : Submodule ℂ P.Space := W.map P.finitePart.toSubmodule.subtype
  have hW'0 : W' ≠ ⊥ := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    intro h
    have hmem : (w : P.Space) ∈ W' := ⟨w, hw, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hw0 (Subtype.ext hmem)
  have hW'fin : ∀ w ∈ W',
      IsFiniteVector (normCompactRepresentation (Ku) π)
        w := by
    rintro _ ⟨y, -, rfl⟩
    exact (hfin y).1 y.2
  have hW'K : ∀ k : Ku, ∀ w ∈ W', π k w ∈ W' := by
    intro k w hw
    have h1 : π k w ∈ orbitSpan ((linearRepresentation π).comp
        (Ku).subtype) w :=
      action_mem_orbitSpan _ k w
    rw [← horb] at h1
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨k', rfl⟩
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨P.compactAction k' y, hWK k' y hy, rfl⟩
  have hW'der : ∀ (Y : HarrisUnitaryLieModel n J (e C.distinguished)), ∀ w ∈ W', ∃ w' ∈ W',
      HasDerivAt (fun t : ℝ => π (harrisUnitaryExp n J (e C.distinguished) (t • Y)) w) w' 0 := by
    intro Y w hw
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨X, hX⟩ := exists_pointsExp_eq_harrisUnitaryExp D C e hpos Y
    refine ⟨(P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) y : P.Space), ⟨_, hWL _ y hy, rfl⟩, ?_⟩
    convert P.differentiates X y using 1
    funext t
    change P.action (((harrisReindexedNormOneChart D C e hpos).symm
      (harrisUnitaryExp n J (e C.distinguished) (t • Y)) : AlgebraInvolution.Points σ ℝ))
        (y : P.Space) = _
    rw [hX t]
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, hyx⟩ := harrisUnitary_mem_of_isFiniteVector hπc hirr.2 hadm hW'0 hW'fin hW'K
    hW'der ((hfin x).1 x.2)
  have : y = x := Subtype.ext hyx
  rwa [← this]

end Transport

/-- **Harish-Chandra's irreducibility of the `K_∞`-finite vectors.** Under the Harris rank
alternative, the `K_∞`-finite vectors of an irreducible admissible Hilbert representation of
`GG(ℝ)` with a central character form an irreducible `(𝔤_ℂ, K_∞)`-module. -/
theorem harrisRealFinitePartIrreducibility :
    HarrisRealFinitePartIrreducibilityStatement.{u,v,w,h} D C := by
  intro hr ω P hP
  obtain ⟨e⟩ : Nonempty ((E →+* ℝ) ≃ Fin (Nat.card (E →+* ℝ))) := ⟨Finite.equivFin _⟩
  exact isIrreducibleGKModule_of_placeEquiv D C e hr ω P hP

end Langlands.Shimura.KottwitzReal
