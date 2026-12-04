import Langlands.Representation.Archimedean.MatrixRootGeneration
import Langlands.Representation.CommutingFactorProjections
import Langlands.Representation.CyclicRestriction
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientMatrixFactor
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement

/-! # The finite-dimensional distinguished Harris Lie constituent -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField AlgebraInvolution _root_.Algebra Langlands.Archimedean AlgebraicCurve
open LieAlgebra.SpecialLinear (sl single)
open scoped Polynomial TensorProduct Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "Places" => (E →+* ℝ)
local notation "place" => C.distinguished
local notation "Gcoeff" => AlgebraInvolution.baseChange D.rationalInvolution K
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (ℂ ⊗[K] W)
local notation "GLn" => Langlands.GeneralLinear n ℂ
local notation "Gprod" => ((Places → GLn) × ℂˣ)

/-- The coefficient representation of the distinguished matrix factor. -/
abbrev cmHarrisCoefficientFactorRep : Representation ℂ GLn V :=
  (ρ.pointRepresentation ℂ).comp (cmHarrisCoefficientPointFactor (K := K) D C ℂ)

section Roots

variable (i j : Fin n) (hij : i ≠ j)

local notation "rootX" a:max b:max =>
  cmHarrisCoefficientTangent (K := K) D C ℂ (Matrix.single a b 1)

private theorem anti_rootX : ((Gcoeff).baseChange ℂ) (rootX i j) = -(rootX i j) :=
  cmHarrisCoefficientTangent_anti D C ℂ _

include hij in
private theorem rootX_sq : (rootX i j) * (rootX i j) = 0 :=
  cmHarrisCoefficientTangent_sq_zero D C ℂ _
    (Matrix.single_mul_single_of_ne (1 : ℂ) i j i hij.symm 1)

private theorem rootX_eqn : (rootX i j) + ((Gcoeff).baseChange ℂ) (rootX i j) =
    algebraMap ℂ (ℂ ⊗[K] (K ⊗[ℚ] A)) 0 := by
  exact cmHarrisCoefficientTangent_eqn D C ℂ _

private def rootCurve : (Gcoeff).Points ℂ[X] :=
  (Gcoeff).squareZeroPolynomialPoint (rootX i j) (anti_rootX D C i j) (rootX_sq D C i j hij)

private theorem eval_rootCurve (s : ℂ) :
    polynomialPoint (rootCurve (K := K) D C i j hij) s =
      cmHarrisCoefficientPointFactor (K := K) D C ℂ (Langlands.GeneralLinear.transvectionUnit i j hij s) := by
  change (Gcoeff).pointsMap _ ((Gcoeff).squareZeroPolynomialPoint (rootX i j) _ _) = _
  rw [polynomialPoint_squareZero, cmHarrisCoefficientPointFactor_transvection]

private theorem eval_rootCurve_zero : polynomialPoint (rootCurve (K := K) D C i j hij) 0 = 1 := by
  change (Gcoeff).pointsMap _ ((Gcoeff).squareZeroPolynomialPoint (rootX i j) _ _) = _
  rw [polynomialPoint_squareZero, squareZeroPoint_zero]

private theorem jet_rootCurve (s : ℂ) :
    (Gcoeff).pointsMap ((polynomialJet s).restrictScalars K) (rootCurve D C i j hij) =
      (Gcoeff).pointsMap (DualRing.inl (R := K)) (polynomialPoint (rootCurve D C i j hij) s) *
        (Gcoeff).tangentPoint (rootX i j) 0 (rootX_eqn D C i j) :=
  jet_squareZeroPolynomialPoint _ _ _ _ _ _

private theorem tangentDifferential_root
    (σ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hσ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ)
    (a b : Fin n) (hab : a ≠ b) :
    ρ.tangentDifferential (cmHarrisCoefficientTangent (K := K) D C ℂ (Matrix.single a b 1)) 0
      (rootX_eqn D C a b) = σ (harrisDistinguishedLie place (single a b hab 1)) :=
  (cmHarrisDifferential_distinguished_apply D C ρ σ hσ (single a b hab 1)).symm

private theorem stable_root_of_point
    (σ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hσ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ)
    (i j : Fin n) (hij : i ≠ j) (U : Submodule ℂ V)
    (hU : ∀ g v, v ∈ U → cmHarrisCoefficientFactorRep D C ρ g v ∈ U) (v : V) (hv : v ∈ U) :
    σ (harrisDistinguishedLie place (single i j hij 1)) v ∈ U := by
  rw [← tangentDifferential_root D C ρ σ hσ i j hij]
  apply stable_tangent_of_polynomialPoint ρ (rootCurve D C i j hij) (rootX i j) 0 (rootX_eqn D C i j)
    (jet_rootCurve D C i j hij) (eval_rootCurve_zero D C i j hij) U _ v hv
  intro a w hw
  rw [eval_rootCurve D C i j hij]
  exact hU _ _ hw

private theorem stable_point_of_root
    (σ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hσ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ)
    (i j : Fin n) (hij : i ≠ j) (U : Submodule ℂ V)
    (hU : ∀ v, v ∈ U → σ (harrisDistinguishedLie place (single i j hij 1)) v ∈ U)
    (a : ℂ) (v : V) (hv : v ∈ U) :
    cmHarrisCoefficientFactorRep D C ρ (Langlands.GeneralLinear.transvectionUnit i j hij a) v ∈ U := by
  have h := stable_polynomialPoint_of_tangent ρ (rootCurve D C i j hij) (rootX i j) 0 (rootX_eqn D C i j)
    (jet_rootCurve D C i j hij) (eval_rootCurve_zero D C i j hij) U
    (by simpa only [tangentDifferential_root D C ρ σ hσ i j hij] using hU) a v hv
  rw [eval_rootCurve D C i j hij] at h
  exact h

private theorem commute_root_of_point
    (σ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hσ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ)
    (i j : Fin n) (hij : i ≠ j) (T : Module.End ℂ V)
    (hT : ∀ g v, T (cmHarrisCoefficientFactorRep D C ρ g v) = cmHarrisCoefficientFactorRep D C ρ g (T v))
    (v : V) : T (σ (harrisDistinguishedLie place (single i j hij 1)) v) =
      σ (harrisDistinguishedLie place (single i j hij 1)) (T v) := by
  rw [← tangentDifferential_root D C ρ σ hσ i j hij]
  apply commute_tangent_of_polynomialPoint ρ (rootCurve D C i j hij) (rootX i j) 0 (rootX_eqn D C i j)
    (jet_rootCurve D C i j hij) (eval_rootCurve_zero D C i j hij) T _ v
  intro a w
  rw [eval_rootCurve D C i j hij]
  exact hT _ _

end Roots

private theorem cmHarrisProductFactor_commuting (p : Gprod) :
    ∃ (g : GLn) (q : Gprod), p = cmHarrisProductFactor D C ℂ g * q ∧
      ∀ h : GLn, Commute (cmHarrisProductFactor D C ℂ h) q := by
  let g := p.1 place
  let q := (cmHarrisProductFactor D C ℂ g)⁻¹ * p
  have hq : q.1 place = 1 := by
    change (if place = place then g else 1)⁻¹ * p.1 place = 1
    simp [g]
  refine ⟨g, q, (mul_inv_cancel_left _ _).symm, fun h => ?_⟩
  apply Prod.ext
  · funext j
    change (if j = place then h else 1) * q.1 j = q.1 j * (if j = place then h else 1)
    by_cases hj : j = place
    · subst j
      simp [hq]
    · simp [hj]
  · change 1 * q.2 = q.2 * 1
    rw [one_mul, mul_one]

private theorem exists_coefficient_group_projections [FiniteDimensional K W]
    (hirr : (ρ.pointRepresentation (AlgebraicClosure K)).IsIrreducible) :
    ∃ S : Subrepresentation (cmHarrisCoefficientFactorRep D C ρ), S.toRepresentation.IsIrreducible ∧
      ∀ v : V, v ≠ 0 → ∃ T : Representation.IntertwiningMap (cmHarrisCoefficientFactorRep D C ρ) S.toRepresentation, T v ≠ 0 := by
  let e := cmHarrisCoefficientGroupChart (K := K) D C ℂ
  let R : Representation ℂ Gprod V := (ρ.pointRepresentation ℂ).comp e.symm.toMonoidHom
  have hR : R.IsIrreducible :=
    (Langlands.Clifford.isIrreducible_comp_iff (ρ.pointRepresentation ℂ) e.symm.toMonoidHom
      (fun q => ⟨e q, congrArg (ρ.pointRepresentation ℂ) (e.symm_apply_apply q).symm⟩)).mpr
        (ρ.isIrreducible_pointRepresentation_of_absolute hirr)
  exact Langlands.exists_commutingFactorProjections (cmHarrisProductFactor D C ℂ) R hR
    (cmHarrisProductFactor_commuting D C)

private def restrictLie {X Y : Type} [LieRing X] [LieAlgebra ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (π : X →ₗ⁅ℂ⁆ Module.End ℂ Y) (U : Submodule ℂ Y) (h : ∀ X v, v ∈ U → π X v ∈ U) :
    X →ₗ⁅ℂ⁆ Module.End ℂ U where
  toFun X := (π X).restrict (h X)
  map_add' X Z := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_add π X Z) v.val)
  map_smul' c X := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_smul π c X) v.val)
  map_lie' {X Z} := LinearMap.ext fun v => Subtype.ext (by
    change π ⁅X, Z⁆ v.val = π X (π Z v.val) - π Z (π X v.val)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket] <;> rfl)

private theorem scalar_preserves {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (α : Representation ℂ GLn X) (hα : α.IsIrreducible) (a : ℂˣ) (S : Submodule ℂ X) :
    ∀ x ∈ S, α (Langlands.GeneralLinear.scalar a) x ∈ S := by
  let A : α.IntertwiningMap α :=
    { toLinearMap := α (Langlands.GeneralLinear.scalar a)
      isIntertwining' g := by
        change α (Langlands.GeneralLinear.scalar a) * α g = α g * α (Langlands.GeneralLinear.scalar a)
        rw [← _root_.map_mul, ← _root_.map_mul, Matrix.GeneralLinearGroup.scalar_commute a g] }
  obtain ⟨c, hc⟩ := Langlands.CyclicRestriction.end_eq_smul_one α hα A
  intro x hx
  change A.toLinearMap x ∈ S
  rw [hc]
  exact S.smul_mem c hx

private theorem lifts_subspace_stability {X : Type} [AddCommGroup X] [Module ℂ X]
    (α : Representation ℂ GLn X) (S : Submodule ℂ X) (hn : 1 < n)
    (hsc : ∀ (a : ℂˣ) (x : X), x ∈ S → α (Langlands.GeneralLinear.scalar a) x ∈ S)
    (hrt : ∀ (i j : Fin n) (hij : i ≠ j) (t : ℂ) (x : X), x ∈ S →
      α (Langlands.GeneralLinear.transvectionUnit i j hij t) x ∈ S) :
    ∀ g x, x ∈ S → α g x ∈ S := by
  let stabilizer : Subgroup GLn :=
    { carrier := {g | (∀ x ∈ S, α g x ∈ S) ∧ (∀ x ∈ S, α g⁻¹ x ∈ S)}
      one_mem' := by simp
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · rw [_root_.map_mul, Module.End.mul_apply]
          exact ha _ (hb _ hx)
        · rw [mul_inv_rev, _root_.map_mul, Module.End.mul_apply]
          exact hb' _ (ha' _ hx)
      inv_mem' := fun {g} hg => ⟨hg.2, by simpa only [inv_inv] using hg.1⟩ }
  have hh : stabilizer = ⊤ := by
    apply generalLinear_eq_top_of_scalar_transvection hn
    · intro a
      exact ⟨hsc a, by simpa only [map_inv] using hsc a⁻¹⟩
    · intro i j hij t
      have hinv : (Langlands.GeneralLinear.transvectionUnit i j hij t)⁻¹ =
          Langlands.GeneralLinear.transvectionUnit i j hij (-t) := Units.ext rfl
      exact ⟨hrt i j hij t, by simpa only [hinv] using hrt i j hij (-t)⟩
  intro g
  have hg : g ∈ stabilizer := hh ▸ Subgroup.mem_top g
  exact hg.1

/-- The distinguished restriction of an absolutely irreducible coefficient has a finite
irreducible Lie constituent whose intertwining projections separate vectors. -/
theorem exists_cmHarrisCoefficientLieFactor [FiniteDimensional K W]
    (hirr : (ρ.pointRepresentation (AlgebraicClosure K)).IsIrreducible)
    (σ : HarrisLieAlgebra n Places →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hσ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) σ) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X) (_ : FiniteDimensional ℂ X)
      (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ X), IsIrreducibleLieRepresentation π ∧
      ∀ (v : V), v ≠ 0 → ∃ T : V →ₗ[ℂ] X, T v ≠ 0 ∧
        ∀ Y w, T (σ (harrisDistinguishedLie place Y) w) = π Y (T w) := by
  classical
  obtain ⟨S, hS, hproj⟩ := exists_coefficient_group_projections D C ρ hirr
  let π := σ.comp (harrisDistinguishedLie place)
  have hstable : ∀ Y w, w ∈ S.toSubmodule → π Y w ∈ S.toSubmodule :=
    sl_stable_of_single π S.toSubmodule fun i j hij v hv =>
      stable_root_of_point D C ρ σ hσ i j hij _ (fun g _ h => S.apply_mem_toSubmodule g h) v hv
  let πS := restrictLie π S.toSubmodule hstable
  let α := S.toRepresentation
  let : α.IsIrreducible := hS
  have : Nontrivial α.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ GLn) α.asModule
  have : Nontrivial S.toSubmodule := α.asModuleEquiv.symm.surjective.nontrivial
  refine ⟨S.toSubmodule, inferInstance, inferInstance, inferInstance, πS, ⟨inferInstance, ?_⟩, ?_⟩
  · intro U hU
    let U' := U.map S.toSubmodule.subtype
    have hπU : ∀ Y w, w ∈ U' → π Y w ∈ U' := by
      rintro Y w ⟨u, hu, rfl⟩
      exact ⟨πS Y u, hU Y u hu, rfl⟩
    have htr (i j : Fin n) (hij : i ≠ j) (t : ℂ) (u : S.toSubmodule) (hu : u ∈ U) :
        α (Langlands.GeneralLinear.transvectionUnit i j hij t) u ∈ U := by
      have H := stable_point_of_root D C ρ σ hσ i j hij U' (hπU (single i j hij 1)) t
        u.val (Submodule.mem_map_of_mem hu)
      obtain ⟨u', hu', he⟩ := H
      exact (Subtype.ext he : u' = α (Langlands.GeneralLinear.transvectionUnit i j hij t) u) ▸ hu'
    let P : Subrepresentation α := ⟨U, fun g _ hu =>
      lifts_subspace_stability α U C.rank_gt_one (fun a => scalar_preserves α hS a U) htr g _ hu⟩
    rcases eq_bot_or_eq_top P with h | h <;>
      first | exact Or.inl (congrArg Subrepresentation.toSubmodule h)
            | exact Or.inr (congrArg Subrepresentation.toSubmodule h)
  · intro v hv
    obtain ⟨T, hT⟩ := hproj v hv
    let Q := S.toSubmodule.subtype.comp T.toLinearMap
    have hQ (g : GLn) (w : V) : Q (cmHarrisCoefficientFactorRep D C ρ g w) =
        cmHarrisCoefficientFactorRep D C ρ g (Q w) := by
      have he := Representation.IntertwiningMap.isIntertwining _ _ T g w
      exact congrArg Subtype.val he
    refine ⟨T.toLinearMap, hT, fun Y w => Subtype.ext ?_⟩
    exact sl_commute_of_single π Q
      (fun i j hij => commute_root_of_point D C ρ σ hσ i j hij Q hQ) Y w

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
