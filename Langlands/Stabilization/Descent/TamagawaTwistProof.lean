import Langlands.Stabilization.Descent.TamagawaTwist
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Algebra.Category.Grp.Injective

/-! # The relative index of the image of fixed characters -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Tamagawa

namespace Tamagawa

variable {A : Type*} [AddCommGroup A]

private def precomposeReal (g : A →+ A) : (A →+ ℝ) →ₗ[ℝ] (A →+ ℝ) where
  toFun x := x.comp g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def realCoordinates {ι : Type*} (b : Module.Basis ι ℤ A) :
    (A →+ ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun x i := x (b i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := (b.constr ℤ y).toAddMonoidHom
  left_inv x := by
    change (b.constr ℤ (fun i => x.toIntLinearMap (b i))).toAddMonoidHom = x
    rw [b.constr_eq ℤ (f := x.toIntLinearMap) (fun _ => rfl)]
    rfl
  right_inv y := funext (b.constr_basis ℤ y)

private theorem realCoordinates_single {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℤ A)
    (j : ι) : (realCoordinates b).symm (Pi.single j 1) =
      (Int.castAddHom ℝ).comp (b.coord j).toAddMonoidHom := by
  apply (realCoordinates b).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  change (Pi.single j 1 : ι → ℝ) i = (↑(b.repr (b i) j) : ℝ)
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

private theorem det_precomposeReal [Module.Free ℤ A] [Module.Finite ℤ A] (g : A →+ A) :
    (precomposeReal g).det = (↑g.toIntLinearMap.det : ℝ) := by
  classical
  let b := Module.Free.chooseBasis ℤ A
  let e := realCoordinates b
  let G := e.toLinearMap ∘ₗ precomposeReal g ∘ₗ e.symm.toLinearMap
  have hm : LinearMap.toMatrix' G =
      ((Int.castRingHom ℝ).mapMatrix (LinearMap.toMatrix b b g.toIntLinearMap)).transpose := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.transpose_apply]
    change ((realCoordinates b).symm (Pi.single j 1)) (g (b i)) =
      (↑(LinearMap.toMatrix b b g.toIntLinearMap j i) : ℝ)
    rw [realCoordinates_single, LinearMap.toMatrix_apply]
    rfl
  rw [← LinearMap.det_conj _ e, ← LinearMap.det_toMatrix', hm, Matrix.det_transpose,
    ← RingHom.map_det, LinearMap.det_toMatrix]
  rfl

private theorem index_precomposeReal [Module.Free ℤ A] [Module.Finite ℤ A]
    (g : A →+ A) (hg : Function.Injective g) :
    |(precomposeReal g).det| = (↑g.range.index : ℝ) ∧ 0 < |(precomposeReal g).det| := by
  have hinj : Function.Injective g.toIntLinearMap := hg
  have hdet : g.toIntLinearMap.det ≠ 0 := fun h =>
    LinearMap.det_eq_zero_iff_ker_ne_bot.mp h (LinearMap.ker_eq_bot.mpr hinj)
  have hind : g.toIntLinearMap.det.natAbs = g.range.index :=
    Submodule.natAbs_det_equiv g.toIntLinearMap.range (LinearEquiv.ofInjective _ hinj)
  rw [det_precomposeReal, ← hind]
  constructor
  · rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  · exact abs_pos.mpr (Int.cast_ne_zero.mpr hdet)

private theorem det_restrictRange (d : A →+ A) (δ : (A →+ ℝ) →ₗ[ℝ] (A →+ ℝ))
    (hδ : ∀ x a, δ x a = x (d a)) (h : δ.ker ≤ δ.ker.comap δ) :
    (δ.ker.mapQ δ.ker δ h).det =
      (precomposeReal (d.rangeRestrict.comp d.range.subtype)).det := by
  let r : (A →+ ℝ) →ₗ[ℝ] (d.range →+ ℝ) :=
    { toFun := fun x => x.comp d.range.subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heq : δ.ker = r.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hx
      ext ⟨_, a, rfl⟩
      change x (d a) = 0
      rw [← hδ, hx]
      rfl
    · intro hx
      ext a
      rw [hδ]
      exact DFunLike.congr_fun hx (d.rangeRestrict a)
  let e : ((A →+ ℝ) ⧸ δ.ker) ≃ₗ[ℝ] (d.range →+ ℝ) :=
    LinearEquiv.ofBijective (δ.ker.liftQ r heq.le)
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ heq), by
        intro y
        obtain ⟨x, hx⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
          d.range.subtype Subtype.val_injective y
        exact ⟨Submodule.Quotient.mk x, hx⟩⟩
  rw [← LinearMap.det_conj _ e]
  congr 1
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨x, rfl⟩ := δ.ker.mkQ_surjective z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
  ext a
  exact hδ x a.val

private theorem splitDet_index [Module.Free ℤ A] [Module.Finite ℤ A]
    (θ : A ≃+ A) (d : A →+ A) (hd : d = AddMonoidHom.id A - θ.symm.toAddMonoidHom)
    (hker : d.ker = thetaFixed θ) (hdis : thetaFixed θ ⊓ d.range = ⊥) :
    splitDet θ = (↑(thetaFixed θ ⊔ d.range).index : ℝ) ∧ 0 < splitDet θ := by
  have hδ : ∀ x a, splitDifference θ x a = x (d a) := by
    intro x a
    rw [hd]
    exact (map_sub x a (θ.symm a)).symm
  let g := d.rangeRestrict.comp d.range.subtype
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero _).2 ?_
    intro a ha
    have hmem : (a : A) ∈ thetaFixed θ ⊓ d.range := by
      rw [← hker]
      exact ⟨congrArg Subtype.val ha, a.property⟩
    rw [hdis] at hmem
    exact Subtype.ext hmem
  have hi : g.range.index = (thetaFixed θ ⊔ d.range).index := by
    unfold g
    rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype, AddSubgroup.index_map,
      AddMonoidHom.ker_rangeRestrict, hker,
      AddMonoidHom.range_eq_top.mpr d.rangeRestrict_surjective,
      AddSubgroup.index_top, mul_one, sup_comm]
  let : Module.Free ℤ d.range := inferInstanceAs (Module.Free ℤ d.range.toIntSubmodule)
  let : Module.Finite ℤ d.range := inferInstanceAs (Module.Finite ℤ d.range.toIntSubmodule)
  unfold splitDet
  dsimp only
  rw [det_restrictRange d _ hδ, ← hi]
  exact index_precomposeReal g hg

private theorem fixed_image_index {Y : Type*} [AddCommGroup Y] (f : A →+ Y)
    (F B : AddSubgroup A) (hle : B ≤ f.ker) (hdis : F ⊓ f.ker = ⊥) :
    (F ⊔ B).index = (f.comp F.subtype).range.relIndex f.range * B.relIndex f.ker := by
  have hi : (F ⊔ B) ⊓ f.ker = B := by
    rw [sup_comm, sup_inf_assoc_of_le _ hle, hdis, sup_bot_eq]
  have hr : (F ⊔ B).relIndex (F ⊔ f.ker) = B.relIndex f.ker := by
    have hsup : F ⊔ f.ker = (F ⊔ B) ⊔ f.ker := by rw [sup_assoc, sup_eq_right.mpr hle]
    rw [hsup, AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right, hi]
  rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype, f.range_eq_map,
    AddSubgroup.relIndex_map_map, top_sup_eq, AddSubgroup.relIndex_top_right,
    ← hr, mul_comm, AddSubgroup.relIndex_mul_index (sup_le_sup_left hle F)]

end Tamagawa

/-- The relative index in the character lattice computation of VII.7.14. -/
theorem tamagawaTwist : TamagawaTwistStatement := by
  intro A _ _ _ Y _ θ f hf hinj
  let d := AddMonoidHom.id A - θ.symm.toAddMonoidHom
  have hker : d.ker = thetaFixed θ := by
    ext a
    change a - θ.symm a = 0 ↔ θ a = a
    rw [sub_eq_zero, θ.eq_symm_apply]
  have hle : d.range ≤ f.ker := by
    rintro _ ⟨a, rfl⟩
    change f (a - θ.symm a) = 0
    rw [map_sub, ← hf (θ.symm a), θ.apply_symm_apply, sub_self]
  have hdis : thetaFixed θ ⊓ f.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    have hz : (⟨a, ha.1⟩ : thetaFixed θ) = 0 :=
      hinj ((show (f.comp (thetaFixed θ).subtype) ⟨a, ha.1⟩ = 0 from ha.2).trans
        (map_zero _).symm)
    exact congrArg Subtype.val hz
  have hdis' : thetaFixed θ ⊓ d.range = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ hle).trans hdis.le)
  obtain ⟨he, hp⟩ := splitDet_index θ d rfl hker hdis'
  have hj := fixed_image_index f (thetaFixed θ) d.range hle hdis
  refine ⟨hle, he, hj, hp, ?_⟩
  change ((f.comp (thetaFixed θ).subtype).range.relIndex f.range : ℝ) =
    splitDet θ / (d.range.relIndex f.ker : ℝ)
  rw [he, hj, Nat.cast_mul] at hp ⊢
  exact (mul_div_cancel_right₀ _ (right_ne_zero_of_mul hp.ne')).symm

end Langlands.Stabilization.Descent
