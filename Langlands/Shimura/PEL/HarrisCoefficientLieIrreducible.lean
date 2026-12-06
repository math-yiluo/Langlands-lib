import Langlands.Algebra.CentralLieProjection
import Langlands.Representation.Archimedean.CircleDifferentialInvariant
import Langlands.Representation.Archimedean.DiagonalReflectionGeneration
import Langlands.Shimura.PEL.HarrisCoefficientCentralAction
import Langlands.Shimura.PEL.HarrisKottwitzStableInvariants
import Langlands.Shimura.PEL.HarrisPacketCoefficientCircle
import Langlands.Shimura.PEL.HarrisPacketCoefficientCompactAction
import Langlands.Shimura.Unitary.RationalScalarExtension

/-! # Irreducibility of the Harris coefficient differential -/

noncomputable section

open Algebra NumberField Langlands.Archimedean Module
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

open private coefficientTowerEquiv coefficientTowerEquiv_toLieHom
  from Langlands.Shimura.PEL.HarrisCoefficientCentralAction
open private realToComplex complexPlace complexPlace_realToComplex
  from Langlands.Shimura.PEL.HarrisKottwitzStableInvariants

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (L : Type) [Field L] [Algebra ℚ L] [Algebra L ℂ]

local notation "Places" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "σL" => (σ).baseChange L
local notation "G" => AlgebraInvolution.Points σL ℂ
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "B" => Matrix (Fin n) (Fin n) ℂ
local notation "e" => harrisPacketCoefficientGroupChart D C L

local instance harrisCoefficientLieIrreduciblePlacesFintype : Fintype Places := Fintype.ofFinite Places

/-- The diagonal circle as complex points of the coefficient group. -/
def harrisPacketCoefficientComplexCircle (c : Places → Fin n → ℤ) : Circle →* G :=
  ((σ).towerPoints L ℂ).comp ((realToComplex D).comp
    ((D.archimedeanCentralizer C).subtype.comp
      ((ι).groupHom.comp (harrisUnitaryCompactDiagonalCircle d₀ c))))

private theorem complexCircle_chart (c : Places → Fin n → ℤ) (z : Circle) :
    e (harrisPacketCoefficientComplexCircle D C L c z) =
      ((fun i => Langlands.Geometry.Building.GeneralLinearParahoric.diagGL
        (fun j => Circle.toUnits (z ^ c i j))), 1) := by
  let k := harrisUnitaryCompactDiagonalCircle d₀ c z
  let g := ((ι).groupHom k).val
  let b := AlgebraInvolution.baseChangeTowerSimilitudes L ℂ σ
  have hb : b (realToComplex D g) = (σ).towerPoints L ℂ (realToComplex D g) :=
    DFunLike.congr_fun (AlgebraInvolution.baseChangeTowerSimilitudes_toMonoidHom_eq_towerPoints L ℂ σ) _
  change C.scalarGroupSplitting D.totallyRealBasis ℂ
    (b.symm ((σ).towerPoints L ℂ (realToComplex D g))) = _
  rw [← hb, show b.symm (b (realToComplex D g)) = realToComplex D g from b.symm_apply_apply _]
  apply Prod.ext
  · funext i
    apply Units.ext
    have h := complexPlace_realToComplex D C g i
    have hg := congrArg Subtype.val
      ((D.archimedeanCentralizerChartEquiv C).apply_symm_apply ((harrisUnitaryPairInclusion n Places d₀).groupHom k))
    have hm := congrArg (fun q : HarrisRealGroup n Places d₀ =>
      ((q.val.1 : (Places → B)ˣ) : Places → B) i) hg
    change (D.realMatrixEquiv C (g.realElement)) i = ((k.val.val : Places → B) i) at hm
    change ((C.scalarGroupSplitting D.totallyRealBasis ℂ (realToComplex D g)).1 i : B) =
      Matrix.diagonal (fun j => ((z ^ c i j : Circle) : ℂ))
    change ((C.scalarGroupSplitting D.totallyRealBasis ℂ (realToComplex D g)).1 i : B) =
      D.realMatrixEquiv C g.realElement i at h
    rw [h, hm]
    exact harrisUnitaryCompactDiagonalCircle_apply_matrix d₀ c z i
  · erw [C.scalarGroupSplitting_multiplier D.totallyRealBasis ℂ (realToComplex D g)]

private theorem complexCircle_chart_reflection (i : Places) (j : Fin n) :
    e (harrisPacketCoefficientComplexCircle D C L (fun k a => if k = i ∧ a = j then 1 else 0)
      (-1 : Circle)) = (Pi.mulSingle i (diagonalReflection j), 1) := by
  rw [complexCircle_chart]
  congr 1
  funext k
  apply Units.ext
  by_cases hk : k = i
  · subst k
    rw [Pi.mulSingle_eq_same, diagonalReflection_coe]
    change Matrix.diagonal (fun a => (((-1 : Circle) ^ (if i = i ∧ a = j then 1 else 0) : Circle) : ℂ)) = _
    congr 1
    funext a
    by_cases ha : a = j <;> simp [ha]
  · rw [Pi.mulSingle_eq_of_ne hk]
    change Matrix.diagonal (fun a => (((-1 : Circle) ^ (if k = i ∧ a = j then 1 else 0) : Circle) : ℂ)) = 1
    simp [hk, Matrix.diagonal_one]

variable {L} {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]

local notation "ξ" => ℂ ⊗[L] W

private def preservedSubgroup {H V : Type*} [Group H] [AddCommGroup V] [Module ℂ V]
    (r : Representation ℂ H V) (S : Submodule ℂ V) : Subgroup H where
  carrier := {g | Set.MapsTo (r g) S S ∧ Set.MapsTo (r g⁻¹) S S}
  one_mem' := by simp [Set.MapsTo]
  mul_mem' {g h} hg hh := by
    change (_ ∧ _) at hg hh ⊢
    simpa only [map_mul, Module.End.mul_eq_comp, mul_inv_rev, LinearMap.coe_comp] using
      ⟨hg.1.comp hh.1, hh.2.comp hg.2⟩
  inv_mem' {g} hg := by
    change (_ ∧ _) at hg ⊢
    simpa only [inv_inv, and_comm] using hg

private theorem mem_preservedSubgroup_of_central {H V : Type*} [Group H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (r : Representation ℂ H V) [Representation.IsIrreducible r] (S : Submodule ℂ V)
    {g : H} (hg : ∀ h : H, Commute g h) : g ∈ preservedSubgroup r S := by
  have hscalar (g₀ : H) (hg₀ : ∀ h : H, Commute g₀ h) : ∃ c : ℂ, ∀ v, r g₀ v = c • v := by
    let f : Representation.IntertwiningMap r r :=
      { toLinearMap := r g₀
        isIntertwining' := fun h => by
          rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, (hg₀ h).eq] }
    obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      |>.surjective f
    refine ⟨c, fun v => ?_⟩
    have h := congrArg (fun T : Representation.IntertwiningMap r r => T v) hc
    exact h.symm
  change Set.MapsTo (r g) S S ∧ Set.MapsTo (r g⁻¹) S S
  obtain ⟨c, hc⟩ := hscalar g hg
  obtain ⟨c', hc'⟩ := hscalar g⁻¹ (fun h => (hg h).inv_left)
  exact ⟨fun v hv => by rw [hc]; exact S.smul_mem _ hv, fun v hv => by rw [hc']; exact S.smul_mem _ hv⟩

include C in
/-- A subspace invariant under the complexified Lie action of an irreducible
algebraic coefficient representation is invariant under the complex group. -/
theorem isIrreducibleLieRepresentation_harrisCoefficient
    (coeff : (σL).AlgebraicRepresentation W) (hirr : IsIrreducibleCoefficient D coeff) :
    IsIrreducibleLieRepresentation (D.coefficientLie coeff) := by
  let r : Representation ℂ G ξ :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (coeff.act ℂ)
  let _ : Representation.IsIrreducible r := hirr
  have hsimple := (Representation.irreducible_iff_isSimpleModule_asModule r).mp hirr
  let _ : IsSimpleModule (MonoidAlgebra ℂ G) r.asModule := hsimple
  refine ⟨IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) r.asModule, ?_⟩
  intro S hS
  let P := preservedSubgroup r S
  let P' := P.comap (e).symm.toMonoidHom
  have hsurj : Function.Surjective (D.complexTowerLie L) := by
    rw [← coefficientTowerEquiv_toLieHom D C L]
    exact (coefficientTowerEquiv D C L).surjective
  have hcircle (c : Places → Fin n → ℤ) (g : G) (z : Circle) :
      g * harrisPacketCoefficientComplexCircle D C L c z * g⁻¹ ∈ P := by
    let j := harrisPacketCoefficientComplexCircle D C L c
    let X := (ι).lieHom (harrisPacketCoefficientCircleGrading c)
    have hj : HasCircleDifferential (r.comp j) (D.coefficientLie coeff X) :=
      hasCircleDifferential_harrisPacketCoefficientCircle D C coeff c
    let jg := (MulAut.conj g).toMonoidHom.comp j
    have hg := hasCircleDifferential_conj r j hj g
    let T := (σL).pointsAdjoint ℂ g (D.complexTowerLie L X)
    obtain ⟨Y, hY⟩ := hsurj T
    have hconj : r g * D.coefficientLie coeff X * r g⁻¹ = D.coefficientLie coeff Y := by
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply, D.coefficientLie_apply, hY]
      have h := coeff.differential_pointsAdjoint (D.injective_algebraMap_complex L) g
        (D.complexTowerLie L X) (r g⁻¹ x)
      change coeff.differential ℂ (D.injective_algebraMap_complex L) T (r g (r g⁻¹ x)) =
        r g (coeff.differential ℂ (D.injective_algebraMap_complex L) (D.complexTowerLie L X) (r g⁻¹ x)) at h
      have hcancel : r g (r g⁻¹ x) = x := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [hcancel] at h
      exact h.symm
    rw [hconj] at hg
    have hg' : HasCircleDifferential (r.comp jg) (D.coefficientLie coeff Y) := hg
    change jg z ∈ P
    change Set.MapsTo (r (jg z)) S S ∧ Set.MapsTo (r ((jg z)⁻¹)) S S
    rw [← map_inv]
    exact ⟨hg'.mapsTo S (hS Y) z, hg'.mapsTo S (hS Y) z⁻¹⟩
  let insertFactor (i : Places) : Bˣ →* (Places → Bˣ) × ℂˣ :=
    (MonoidHom.mulSingle (fun _ : Places => Bˣ) i).prod (1 : Bˣ →* ℂˣ)
  have hins (i : Places) (x : Bˣ) : insertFactor i x ∈ P' := by
    let Q := P'.comap (insertFactor i)
    have hreflection (j : Fin n) (g : Bˣ) : g * diagonalReflection j * g⁻¹ ∈ Q := by
      let c (k : Places) (a : Fin n) := if k = i ∧ a = j then (1 : ℤ) else 0
      let u := harrisPacketCoefficientComplexCircle D C L c (-1)
      have hu : e u = insertFactor i (diagonalReflection j) :=
        complexCircle_chart_reflection D C L i j
      let f := (e).symm.toMonoidHom.comp (insertFactor i)
      have hf : f (diagonalReflection j) = u := (e).symm_apply_eq.mpr hu.symm
      change f (g * diagonalReflection j * g⁻¹) ∈ P
      rw [map_mul, map_mul, map_inv, hf]
      exact hcircle c (f g) (-1)
    have hscalar (z : ℂˣ) : Matrix.GeneralLinearGroup.scalar (Fin n) z ∈ Q := by
      change (e).symm (insertFactor i (Matrix.GeneralLinearGroup.scalar (Fin n) z)) ∈ P
      apply mem_preservedSubgroup_of_central r S
      intro y
      apply (e).injective
      rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
      apply Prod.ext
      · funext j
        let b := Matrix.GeneralLinearGroup.scalar (Fin n) z
        change Pi.mulSingle (M := fun _ => Bˣ) i b j * (e y).1 j =
          (e y).1 j * Pi.mulSingle (M := fun _ => Bˣ) i b j
        by_cases hj : j = i
        · subst j
          rw [Pi.mulSingle_eq_same, Matrix.GeneralLinearGroup.scalar_commute]
        · simp [Pi.mulSingle_eq_of_ne hj]
      · change 1 * (e y).2 = (e y).2 * 1
        rw [one_mul, mul_one]
    have htop : Q = ⊤ :=
      eq_top_of_conjugate_diagonalReflections_of_scalar (Nat.zero_lt_of_lt C.rank_gt_one) Q hreflection hscalar
    change x ∈ Q
    rw [htop]
    exact Subgroup.mem_top x
  have hall (x : Places → Bˣ) : (x, (1 : ℂˣ)) ∈ P' := by
    have hpartial (s : Finset Places) : ((fun i => if i ∈ s then x i else 1), (1 : ℂˣ)) ∈ P' := by
      induction s using Finset.induction_on with
      | empty =>
        change ((fun _ : Places => (1 : Bˣ)), (1 : ℂˣ)) ∈ P'
        exact P'.one_mem
      | insert i s hi ih =>
        have hprod :
            ((fun k => if k ∈ insert i s then x k else 1), (1 : ℂˣ)) =
              ((fun k => if k ∈ s then x k else 1), (1 : ℂˣ)) * insertFactor i (x i) := by
          apply Prod.ext
          · funext k
            change (if k ∈ insert i s then x k else 1) =
              (if k ∈ s then x k else 1) * Pi.mulSingle (M := fun _ => Bˣ) i (x i) k
            by_cases hki : k = i
            · subst k
              simp [hi]
            · simp [hki]
          · change 1 = 1 * 1
            simp
        exact hprod ▸ P'.mul_mem ih (hins i (x i))
    simpa using hpartial Finset.univ
  have hol (z : ℂˣ) : (1, z) ∈ P' := by
    change (e).symm (1, z) ∈ P
    apply mem_preservedSubgroup_of_central r S
    intro y
    apply (e).injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    apply Prod.ext
    · change 1 * (e y).1 = (e y).1 * 1
      simp
    · change z * (e y).2 = (e y).2 * z
      exact mul_comm _ _
  have hp (g : G) : g ∈ P := by
    have h := P'.mul_mem (hall (e g).1) (hol (e g).2)
    change ((e g).1 * 1, (1 : ℂˣ) * (e g).2) ∈ P' at h
    rw [mul_one, one_mul, Prod.eta] at h
    change (e).symm (e g) ∈ P at h
    exact (e).symm_apply_apply g ▸ h
  let T : Subrepresentation r :=
    { toSubmodule := S
      apply_mem_toSubmodule := fun g _ hx => (hp g : _ ∧ _).1 hx }
  rcases eq_bot_or_eq_top T with h | h
  · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

/-- On removing the multiplier, the discarded central Lie direction already
acts by scalars, so the coefficient differential remains irreducible. -/
theorem isIrreducibleLieRepresentation_harrisUnitaryCoefficient
    (coeff : (σL).AlgebraicRepresentation W) (hirr : IsIrreducibleCoefficient D coeff) :
    IsIrreducibleLieRepresentation ((D.coefficientLie coeff).comp (ι).lieHom) := by
  have hfull := isIrreducibleLieRepresentation_harrisCoefficient D C coeff hirr
  refine ⟨hfull.1, fun S hS => hfull.2 S ?_⟩
  intro X v hv
  let chart := D.complexLieChartEquiv C
  let Y := HarrisUnitaryLieAlgebra.mk (chart X).matrices
  let Z := chart.symm (HarrisLieAlgebra.mk (chart X).factor 0)
  have hsplit : X = (ι).lieHom Y + Z := by
    apply chart.injective
    have hY : chart ((ι).lieHom Y) = HarrisLieAlgebra.mk 0 (chart X).matrices :=
      chart.apply_symm_apply _
    rw [map_add]
    change chart X = chart ((ι).lieHom Y) + chart Z
    rw [hY, show chart Z = HarrisLieAlgebra.mk (chart X).factor 0 from chart.apply_symm_apply _]
    apply HarrisLieAlgebra.ext
    · change (chart X).factor = 0 + (chart X).factor
      rw [zero_add]
    · change (chart X).matrices = (chart X).matrices + 0
      rw [add_zero]
  have hZ (T : D.complexLieAlgebra) : ⁅T, Z⁆ = 0 := by
    apply chart.injective
    change chart ⁅T, Z⁆ = chart 0
    rw [LieEquiv.map_lie, map_zero,
      show chart Z = HarrisLieAlgebra.mk (chart X).factor 0 from chart.apply_symm_apply _]
    apply HarrisLieAlgebra.ext
    · change (chart T).factor * (chart X).factor - (chart X).factor * (chart T).factor = 0
      rw [mul_comm (chart T).factor, sub_self]
    · change (chart T).matrices * 0 - 0 * (chart T).matrices = 0
      rw [mul_zero, zero_mul, sub_zero]
  have hz := Langlands.Algebra.LieCasimir.ι_mem_center_of_lie_eq_zero (R := ℂ) Z hZ
  obtain ⟨c, hc⟩ := D.coefficientLie_central_scalar C coeff hirr hz
  rw [UniversalEnvelopingAlgebra.lift_ι_apply] at hc
  rw [hsplit, map_add, LinearMap.add_apply, hc, LinearMap.smul_apply, Module.End.one_apply]
  exact S.add_mem (hS Y v hv) (S.smul_mem c hv)

/-- The unitary Lie action on the dual coefficient is irreducible. -/
theorem isIrreducibleLieRepresentation_harrisUnitaryDualCoefficient
    (coeff : (σL).AlgebraicRepresentation W) (hirr : IsIrreducibleCoefficient D coeff) :
    IsIrreducibleLieRepresentation ((contragredientLie (D.coefficientLie coeff)).comp (ι).lieHom) := by
  let π := (D.coefficientLie coeff).comp (ι).lieHom
  change IsIrreducibleLieRepresentation (contragredientLie π)
  have hπ := isIrreducibleLieRepresentation_harrisUnitaryCoefficient D C coeff hirr
  refine ⟨(Module.nontrivial_dual_iff ℂ).mpr hπ.1, ?_⟩
  intro S hS
  have hstab (X : HarrisUnitaryLieAlgebra n Places) (v : ξ) (hv : v ∈ S.dualCoannihilator) :
      π X v ∈ S.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator] at hv ⊢
    intro ℓ hℓ
    have h := hv _ (hS X ℓ hℓ)
    change -(ℓ (π X v)) = 0 at h
    exact neg_eq_zero.mp h
  have he := Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)
  rcases hπ.2 S.dualCoannihilator hstab with h | h
  · right
    simpa [h] using he.symm
  · left
    simpa [h] using he.symm

end Langlands.Shimura.KottwitzReal
