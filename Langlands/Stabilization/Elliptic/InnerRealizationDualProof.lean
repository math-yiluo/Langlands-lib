import Langlands.Stabilization.Elliptic.InnerRealizationDual
import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.GroupScheme.Reductive.GeometricTorusFixingInner
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear
import Langlands.Group.MatrixTorusFixingInnerProof
import Langlands.Endoscopy.Data.OutProof

/-! # Proof of the inner-class criterion for realizing isomorphisms -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Multiplicative
open scoped Pointwise CategoryTheory.MonObj

set_option autoImplicit false

/-- A torus over a field of characteristic zero splits over an algebraic closure. -/
theorem isSplitTorus_baseChange_algebraicClosure {F : Type} [Field F] [CharZero F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) :
    IsSplitTorus ((CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).obj T).toGrp := by
  obtain ⟨E, _, _, _, _, hs⟩ := torusFiniteGaloisSplitting F T.toGrp hT
  have : IsSepClosed (AlgebraicClosure F) := IsSepClosure.sep_closed F
  let f : E →ₐ[F] AlgebraicClosure F := IsSepClosed.lift
  let : Algebra E (AlgebraicClosure F) := f.toRingHom.toAlgebra
  let : IsScalarTower F E (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  exact hs.baseChange_fieldTower F E (AlgebraicClosure F) T.toGrp

/-- The image of a homomorphism from the character group of a lattice `ℤ^I` (with values in
`ℂˣ`) into `GL_n(ℂ)` which is simultaneously diagonalized, with diagonal entries given by
evaluation at lattice vectors, is connected: it is the continuous image of `ℂ^I` under
`s ↦ j (ν ↦ exp ⟨ν, s⟩)`. -/
theorem isConnected_range_of_diagonal {Λ : Type} [AddCommGroup Λ] {I : Type} [Finite I]
    (eΛ : Λ ≃ₗ[ℤ] (I → ℤ)) {n : ℕ} (j : (Multiplicative Λ →* ℂˣ) →* GL (Fin n) ℂ)
    (p : GL (Fin n) ℂ) (w : Fin n → Λ)
    (hj : ∀ z, ((p * j z * p⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun k => (z (ofAdd (w k)) : ℂ))) :
    IsConnected (j.range : Set (GL (Fin n) ℂ)) := by
  classical
  cases nonempty_fintype I
  let Φ : (I → ℂ) → (Multiplicative Λ →* ℂˣ) := fun s =>
    { toFun := fun ν => Units.mk0 (Complex.exp (∑ i, ((eΛ ν.toAdd i : ℤ) : ℂ) * s i))
        (Complex.exp_ne_zero _)
      map_one' := by ext; simp
      map_mul' := by
        intro a b
        ext
        simp [add_mul, Finset.sum_add_distrib, Complex.exp_add] }
  have hΦ : ∀ s ν, ((Φ s ν : ℂˣ) : ℂ) = Complex.exp (∑ i, ((eΛ ν.toAdd i : ℤ) : ℂ) * s i) :=
    fun _ _ => rfl
  have hsurj : ∀ z : Multiplicative Λ →* ℂˣ, ∃ s, Φ s = z := by
    intro z
    refine ⟨fun i => Complex.log (z (ofAdd (eΛ.symm (Pi.single i 1))) : ℂ), ?_⟩
    apply MonoidHom.toAdditiveRight.injective
    have key : (MonoidHom.toAdditiveRight (Φ fun i =>
          Complex.log (z (ofAdd (eΛ.symm (Pi.single i 1))) : ℂ))).comp
          eΛ.symm.toLinearMap.toAddMonoidHom =
        (MonoidHom.toAdditiveRight z).comp eΛ.symm.toLinearMap.toAddMonoidHom := by
      refine AddMonoidHom.functions_ext' _ _ _ (fun i => AddMonoidHom.ext_int ?_)
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.single_apply,
        MonoidHom.coe_toAdditiveRight, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        LinearEquiv.coe_coe]
      congr 1
      apply Units.ext
      rw [hΦ, toAdd_ofAdd, LinearEquiv.apply_symm_apply,
        Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
      simp [Complex.exp_log (Units.ne_zero _)]
    refine AddMonoidHom.ext fun ν => ?_
    have := DFunLike.congr_fun key (eΛ ν)
    simpa using this
  have hrange : (j.range : Set (GL (Fin n) ℂ)) = Set.range (fun s => j (Φ s)) := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ := hsurj z
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨Φ s, rfl⟩
  have hval : ∀ s, ((j (Φ s) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      ((p⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun k => Complex.exp (∑ i, ((eΛ (w k) i : ℤ) : ℂ) * s i)) *
        (p : Matrix (Fin n) (Fin n) ℂ) := by
    intro s
    have e1 : j (Φ s) = p⁻¹ * (p * j (Φ s) * p⁻¹) * p := by group
    rw [e1, Units.val_mul, Units.val_mul, hj (Φ s)]
    rfl
  have hcont : Continuous (fun s => ((j (Φ s) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := by
    simp_rw [hval]
    refine (continuous_const.mul ?_).mul continuous_const
    refine Continuous.matrix_diagonal ?_
    exact continuous_pi fun k => Complex.continuous_exp.comp
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
  have hneg : ∀ s, (j (Φ s))⁻¹ = j (Φ (-s)) := by
    intro s
    rw [← map_inv]
    congr 1
    refine MonoidHom.ext fun ν => Units.ext ?_
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, hΦ, hΦ, ← Complex.exp_neg]
    simp [Finset.sum_neg_distrib]
  have hcontGL : Continuous (fun s => j (Φ s)) := by
    rw [Units.continuous_iff]
    refine ⟨hcont, ?_⟩
    simp_rw [hneg]
    exact hcont.comp continuous_neg
  rw [hrange]
  exact isConnected_range hcontGL

section Main

variable {F : Type} [Field F] [NumberField F] {H H' : GroupScheme (Spec (CommRingCat.of F))}
  {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Gal(AlgebraicClosure F/F))}
  {c : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
    (𝒢 : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))}
  {c' : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
    (𝒢' : Set (ComplexGL n × Gal(AlgebraicClosure F/F))))}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
local notation "BCc" => CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
set_option quotPrecheck false in
local notation "𝔇₀" => (⟨n, 𝒢, c⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual
set_option quotPrecheck false in
local notation "𝔇₁" => (⟨n, 𝒢', c'⟩ : MatrixLGroup Gal(AlgebraicClosure F/F)).dual

/-- The inner-class criterion, with the data of the statement as explicit hypotheses. -/
theorem innerRealizationDual_iff (hH : IsQuasiSplit H) (hH' : IsQuasiSplit H')
    (M : DualModel F H ⟨n, 𝒢, c⟩) (M' : DualModel F H' ⟨n, 𝒢', c'⟩) (e e' : H ≅ H')
    (x x' : ComplexGL n) (hx : ∀ y : ComplexGL n, x * y * x⁻¹ ∈ 𝔇₁ ↔ y ∈ 𝔇₀)
    (hx' : ∀ y : ComplexGL n, x' * y * x'⁻¹ ∈ 𝔇₁ ↔ y ∈ 𝔇₀)
    (R : TorusRealization M M' e x) (R' : TorusRealization M M' e' x') :
    (∃ h : rationalPoints ((BC).obj H'),
        (BC).map e'.hom = (BC).map e.hom ≫ (((BC).obj H').innerIso h).hom) ↔
      ∃ h ∈ 𝔇₁, ∀ y ∈ 𝔇₁, x' * x⁻¹ * y * (x' * x⁻¹)⁻¹ = h * y * h⁻¹ := by
  classical
  obtain ⟨b⟩ := nonempty_choice F H hH.isConnectedReductive
  obtain ⟨d, f, hf, y, hyD, hy⟩ := R b
  obtain ⟨d', f', hf', y', hyD', hy'⟩ := R' b
  replace hy : ∀ z, y * (x * M.embed b (dualPullback b d ((BCc).map f.hom) z) * x⁻¹) * y⁻¹ =
      M'.embed d z := hy
  replace hy' : ∀ z, y' * (x' * M.embed b (dualPullback b d' ((BCc).map f'.hom) z) * x'⁻¹) *
      y'⁻¹ = M'.embed d' z := hy'
  let φ : (BCc).obj d.torus ≅ (BCc).obj d'.torus := ((BCc).mapIso f).symm ≪≫ (BCc).mapIso f'
  have hφ : (BCc).map f.hom ≫ φ.hom = (BCc).map f'.hom := by
    change (BCc).map f.hom ≫ (BCc).map f.inv ≫ (BCc).map f'.hom = _
    rw [← Functor.map_comp_assoc, f.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hrel : ∀ z', M'.embed d (dualPullback d d' φ.hom z') =
      y * (x * M.embed b (dualPullback b d' ((BCc).map f'.hom) z') * x⁻¹) * y⁻¹ := by
    intro z'
    rw [← hy, dualPullback_comp, hφ]
  have hsurj : ∀ z₀ : TorusDualPoints b,
      dualPullback b d' ((BCc).map f'.hom) (dualPullback d' b ((BCc).map f'.inv) z₀) = z₀ := by
    intro z₀
    rw [dualPullback_comp, ← Functor.map_comp, f'.hom_inv_id, CategoryTheory.Functor.map_id, dualPullback_id]
  have hd : d.inclusion = CommGroupScheme.groupHom f.inv ≫ b.inclusion ≫ e.hom := by
    rw [hf, ← Category.assoc]
    change d.inclusion = CommGroupScheme.groupHom (f.inv ≫ f.hom) ≫ d.inclusion
    rw [f.inv_hom_id]
    exact (Category.id_comp _).symm
  have keyF : d.inclusion ≫ e.inv ≫ e'.hom =
      CommGroupScheme.groupHom (f.inv ≫ f'.hom) ≫ d'.inclusion := by
    rw [hd]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hf', ← Category.assoc]
    rfl
  have key : (BC).map d.inclusion ≫ (BC).map e.inv ≫ (BC).map e'.hom =
      CommGroupScheme.groupHom φ.hom ≫ (BC).map d'.inclusion := by
    rw [← Functor.map_comp, ← Functor.map_comp, keyF, Functor.map_comp]
    change (BC).map (CommGroupScheme.groupHom f.inv ≫ CommGroupScheme.groupHom f'.hom) ≫ _ =
      ((BC).map (CommGroupScheme.groupHom f.inv) ≫
        (BC).map (CommGroupScheme.groupHom f'.hom)) ≫ _
    rw [Functor.map_comp]
  constructor
  · rintro ⟨h, hh⟩
    have hinner : (((BC).obj H').innerIso h).hom = (BC).map e.inv ≫ (BC).map e'.hom := by
      rw [hh, ← Category.assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    have hcomp : d.IsConjugationComparison (AlgebraicClosure F) d' h φ := by
      change (BC).map d.inclusion ≫ (((BC).obj H').innerIso h).hom =
        CommGroupScheme.groupHom φ.hom ≫ (BC).map d'.inclusion
      rw [hinner]
      exact key
    obtain ⟨w, hwD, hw⟩ := (M'.compare d d' φ).mp ⟨h, hcomp⟩
    have hcomm : ∀ s ∈ (M.embed b).range,
        x⁻¹ * (y⁻¹ * w * y') * x' * s = s * (x⁻¹ * (y⁻¹ * w * y') * x') := by
      rintro s ⟨z₀, rfl⟩
      have h1 := hw (dualPullback d' b ((BCc).map f'.inv) z₀)
      rw [hrel, ← hy', hsurj] at h1
      calc x⁻¹ * (y⁻¹ * w * y') * x' * M.embed b z₀
          = x⁻¹ * y⁻¹ * (w * (y' * (x' * M.embed b z₀ * x'⁻¹) * y'⁻¹) * w⁻¹) * (y * x) *
              (x⁻¹ * (y⁻¹ * w * y') * x') := by group
        _ = x⁻¹ * y⁻¹ * (y * (x * M.embed b z₀ * x⁻¹) * y⁻¹) * (y * x) *
              (x⁻¹ * (y⁻¹ * w * y') * x') := by rw [h1]
        _ = M.embed b z₀ * (x⁻¹ * (y⁻¹ * w * y') * x') := by group
    have hK : y⁻¹ * w * y' ∈ 𝔇₁ := mul_mem (mul_mem (inv_mem hyD) hwD) hyD'
    have hnorm : ∀ yy : ComplexGL n, x⁻¹ * (y⁻¹ * w * y') * x' * yy *
        (x⁻¹ * (y⁻¹ * w * y') * x')⁻¹ ∈ 𝔇₀ ↔ yy ∈ 𝔇₀ := by
      intro yy
      rw [← hx, show x * (x⁻¹ * (y⁻¹ * w * y') * x' * yy * (x⁻¹ * (y⁻¹ * w * y') * x')⁻¹) *
          x⁻¹ = (y⁻¹ * w * y') * (x' * yy * x'⁻¹) * (y⁻¹ * w * y')⁻¹ by group,
        mul_mem_cancel_right (inv_mem hK), mul_mem_cancel_left hK, hx']
    obtain ⟨p, wt, hp⟩ := (M.isDual b).2.2.1
    have hSdiag : ∃ q : GL (Fin n) ℂ, ∀ s ∈ (M.embed b).range, ∃ dd : Fin n → ℂ,
        ((q * s * q⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal dd := by
      refine ⟨p, ?_⟩
      rintro s ⟨z, rfl⟩
      exact ⟨_, hp z⟩
    obtain ⟨I, _, ⟨eΛ⟩⟩ :=
      (isSplitTorus_baseChange_algebraicClosure b.torus b.isMaximal.1).exists_cocharacterCoordinates
    have hSconn : IsConnected ((M.embed b).range : Set (GL (Fin n) ℂ)) :=
      isConnected_range_of_diagonal eΛ (M.embed b) p wt hp
    obtain ⟨t, htS, ht⟩ := Langlands.Group.matrixTorusFixingInner n 𝔇₀ (M.embed b).range
      (Endoscopy.Data.isPolynomiallyDefined_dual M.algebraic) c M.reductive (M.isDual b).2.1
      hSconn hSdiag (M.isDual b).2.2.2.1 _ hnorm hcomm
    have htD : t ∈ 𝔇₀ := (M.isDual b).2.1 htS
    refine ⟨x' * t * x'⁻¹ * (y⁻¹ * w * y')⁻¹, mul_mem ((hx' t).2 htD) (inv_mem hK),
      fun yy hyy => ?_⟩
    have hy₁ : x'⁻¹ * ((y⁻¹ * w * y')⁻¹ * yy * (y⁻¹ * w * y')) * x' ∈ 𝔇₀ := by
      rw [← hx', show x' * (x'⁻¹ * ((y⁻¹ * w * y')⁻¹ * yy * (y⁻¹ * w * y')) * x') * x'⁻¹ =
        (y⁻¹ * w * y')⁻¹ * yy * (y⁻¹ * w * y') by group]
      exact mul_mem (mul_mem (inv_mem hK) hyy) hK
    have h2 := ht _ hy₁
    calc x' * x⁻¹ * yy * (x' * x⁻¹)⁻¹
        = x' * (x⁻¹ * (y⁻¹ * w * y') * x' *
            (x'⁻¹ * ((y⁻¹ * w * y')⁻¹ * yy * (y⁻¹ * w * y')) * x') *
            (x⁻¹ * (y⁻¹ * w * y') * x')⁻¹) * x'⁻¹ := by group
      _ = x' * (t * (x'⁻¹ * ((y⁻¹ * w * y')⁻¹ * yy * (y⁻¹ * w * y')) * x') * t⁻¹) * x'⁻¹ := by
          rw [h2]
      _ = x' * t * x'⁻¹ * (y⁻¹ * w * y')⁻¹ * yy * (x' * t * x'⁻¹ * (y⁻¹ * w * y')⁻¹)⁻¹ := by
          group
  · rintro ⟨h', hh'D, hconj⟩
    have hwD : y * h'⁻¹ * y'⁻¹ ∈ 𝔇₁ := mul_mem (mul_mem hyD (inv_mem hh'D)) (inv_mem hyD')
    have hw : ∀ z', (y * h'⁻¹ * y'⁻¹) * M'.embed d' z' * (y * h'⁻¹ * y'⁻¹)⁻¹ =
        M'.embed d (dualPullback d d' φ.hom z') := by
      intro z'
      rw [hrel, ← hy' z']
      have hv : x * M.embed b (dualPullback b d' ((BCc).map f'.hom) z') * x⁻¹ ∈ 𝔇₁ :=
        (hx _).2 ((M.isDual b).2.1 ⟨_, rfl⟩)
      have hc := hconj _ hv
      have hc' : x' * M.embed b (dualPullback b d' ((BCc).map f'.hom) z') * x'⁻¹ =
          h' * (x * M.embed b (dualPullback b d' ((BCc).map f'.hom) z') * x⁻¹) * h'⁻¹ := by
        rw [← hc]
        group
      rw [hc']
      group
    obtain ⟨g, hg⟩ := (M'.compare d d' φ).mpr ⟨_, hwD, hw⟩
    replace hg : (BC).map d.inclusion ≫ (((BC).obj H').innerIso g).hom =
        CommGroupScheme.groupHom φ.hom ≫ (BC).map d'.inclusion := hg
    let ψ : (BC).obj H' ≅ (BC).obj H' :=
      ((BC).mapIso e).symm ≪≫ (BC).mapIso e' ≪≫ (((BC).obj H').innerIso g).symm
    have hψ : (BC).map d.inclusion ≫ ψ.hom = (BC).map d.inclusion := by
      change (BC).map d.inclusion ≫ (BC).map e.inv ≫ (BC).map e'.hom ≫
        (((BC).obj H').innerIso g).inv = _
      calc _ = ((BC).map d.inclusion ≫ (BC).map e.inv ≫ (BC).map e'.hom) ≫
            (((BC).obj H').innerIso g).inv := by simp only [Category.assoc]
        _ = ((BC).map d.inclusion ≫ (((BC).obj H').innerIso g).hom) ≫
            (((BC).obj H').innerIso g).inv := by rw [key, hg]
        _ = _ := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨m, hm⟩ := GroupScheme.exists_innerIso_of_comp_baseChange_eq
      hH'.isConnectedReductive d.inclusion d.isMaximal ψ hψ
    refine ⟨g * m, ?_⟩
    rw [GroupScheme.innerIso_mul_hom, hm]
    change (BC).map e'.hom = (BC).map e.hom ≫ ((BC).map e.inv ≫ (BC).map e'.hom ≫
      (((BC).obj H').innerIso g).inv) ≫ (((BC).obj H').innerIso g).hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Functor.map_comp_assoc, e.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Main

/-- Proof of `InnerRealizationDualStatement`. -/
theorem innerRealizationDual : InnerRealizationDualStatement :=
  fun hH hH' M M' e e' x x' hx hx' R R' =>
    innerRealizationDual_iff hH hH' M M' e e' x x' hx hx' R R'

end Langlands.Stabilization.Elliptic
