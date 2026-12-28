import Langlands.Endoscopy.Rigid.Global.AdelicBand
import Langlands.ClassFieldTheory.Global.RelativeWeilMap
import Langlands.Global.HeckeNormPowerGaloisInvariance

/-! # Hilbert 90 for the units of the geometric adèles

For an open subgroup of the absolute Galois group a locally constant crossed
homomorphism is principal. We descend to idèles of a finite Galois extension,
using the idèle-class vanishing theorem and ordinary Hilbert 90 there.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GeometricAdeles

open Galois NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global
open scoped TensorProduct NumberField

universe u

section Finite

variable {K E : Type u} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
  [IsGalois K E]

set_option maxHeartbeats 900000 in
private theorem principal_error (z : Gal(E/K) → Ideles E)
    (hz : ∀ g h, z (g * h) = z g * ideleEquiv g.toRingEquiv (z h)) :
    ∃ a : Ideles E, ∀ g, ∃ x : Eˣ, IdeleGroup.unitEmbedding (𝓞 E) E x =
      z g / (ideleEquiv g.toRingEquiv a / a) := by
  let f : Gal(E/K) → IdeleClassGroup (𝓞 E) E := fun g => QuotientGroup.mk (z g)
  have hf (g h : Gal(E/K)) : f (g * h) = f g * relativeIdeleClassAut K E g (f h) := by
    unfold f
    rw [hz, QuotientGroup.mk_mul]
    rfl
  obtain ⟨c, hc⟩ := RelativeWeilGroup.exists_eq_div_of_cocycle f hf
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨a, fun g => ?_⟩
  have e : (QuotientGroup.mk (z g) : IdeleClassGroup (𝓞 E) E) =
      QuotientGroup.mk (ideleEquiv g.toRingEquiv a / a) := by
    rw [QuotientGroup.mk_div]
    exact hc g
  exact QuotientGroup.eq_iff_div_mem.mp e

omit [IsGalois K E] in
private theorem correct_error {D : Type u} [CommGroup D]
    (A : Gal(E/K) → D →* D) (hA : ∀ g h a, A (g * h) a = A g (A h a))
    (j : Eˣ →* D) (hj : Function.Injective j) (he : ∀ g b, j (g • b) = A g (j b))
    (z : Gal(E/K) → D) (hz : ∀ g h, z (g * h) = z g * A g (z h))
    (a : D) (hu : ∀ g, ∃ x, j x = z g / (A g a / a)) :
    ∃ c, ∀ g, z g = A g c / c := by
  let d (g : Gal(E/K)) := A g a / a
  have hd (g h : Gal(E/K)) : d (g * h) = d g * A g (d h) := by
    unfold d
    rw [map_div, mul_comm, div_mul_div_cancel, hA]
  choose x hx using hu
  change ∀ g, j (x g) = z g / d g at hx
  have hx' : groupCohomology.IsMulCocycle₁ x := by
    intro g h
    apply hj
    rw [map_mul, he, hx, hx, hx, hz, hd, map_div (A g) (z h) (d h),
      mul_comm _ (z g / d g), div_mul_div_comm (z g) (d g)]
  obtain ⟨b, hb⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units x hx'
  refine ⟨j b * a, fun g => ?_⟩
  have h := congrArg j (hb g)
  rw [map_div, he, hx] at h
  rw [map_mul, ← div_mul_div_comm]
  exact (div_eq_iff_eq_mul.mp h.symm)

set_option maxHeartbeats 900000 in
/-- Vanishing on the idèle classes and on principal idèles implies vanishing
on the idèles themselves. -/
theorem idele_coboundary (z : Gal(E/K) → Ideles E)
    (hz : ∀ g h, z (g * h) = z g * ideleEquiv g.toRingEquiv (z h)) :
    ∃ a : Ideles E, ∀ g, z g = ideleEquiv g.toRingEquiv a / a := by
  obtain ⟨a, hu⟩ := principal_error z hz
  refine correct_error (fun g : Gal(E/K) =>
    (ideleEquiv g.toRingEquiv).toMulEquiv.toMonoidHom) ?_
    (IdeleGroup.unitEmbedding (𝓞 E) E) ?_ ?_ z hz a hu
  · intro g h b
    change ideleEquiv (h.toRingEquiv.trans g.toRingEquiv) b = _
    rw [ideleEquiv_trans]
    rfl
  · intro x y h
    exact Units.ext ((AdeleRing.algebraMap_injective (𝓞 E) E) (congrArg Units.val h))
  · intro g b
    exact (ideleEquiv_diagonal g.toRingEquiv b).symm

end Finite

variable {F : Type u} [Field F] [NumberField F]
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F

section Extension

variable (E : IntermediateField F (AlgebraicClosure F))

/-- Extend the coefficients of a finite adelic tensor to the algebraic closure. -/
def upTensor : E ⊗[F] Adeles F →ₐ[F] GeometricAdeles F :=
  Algebra.TensorProduct.map E.val (AlgHom.id F (Adeles F))

theorem upTensor_injective : Function.Injective (upTensor E) :=
  TensorProduct.map_injective_of_flat_flat E.val.toLinearMap
    (AlgHom.id F (Adeles F)).toLinearMap E.val.injective Function.injective_id

private theorem repr_act {I : Type*} (b : Module.Basis I F (Adeles F))
    (σ : Γ) (x : GeometricAdeles F) (i : I) :
    (b.baseChange (AlgebraicClosure F)).repr (act σ x) i =
      σ ((b.baseChange (AlgebraicClosure F)).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    rw [act_tmul, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul]
    simp [Algebra.smul_def]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem exists_upTensor (x : GeometricAdeles F)
    (h : ∀ σ ∈ E.fixingSubgroup, act σ x = x) : ∃ y, upTensor E y = x := by
  classical
  have : IsGalois E (AlgebraicClosure F) := IsGalois.tower_top_of_isGalois F E _
  let b := Module.Free.chooseBasis F (Adeles F)
  let c := (b.baseChange (AlgebraicClosure F)).repr x
  have hc (i) : c i ∈ Set.range (algebraMap E (AlgebraicClosure F)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    change (σ.restrictScalars F) ((b.baseChange (AlgebraicClosure F)).repr x i) = _
    rw [← repr_act, h (σ.restrictScalars F) (E.fixingSubgroupEquiv.symm σ).property]
  choose y hy using hc
  refine ⟨∑ i ∈ c.support, y i ⊗ₜ[F] b i, ?_⟩
  calc
    _ = ∑ i ∈ c.support, c i • (b.baseChange (AlgebraicClosure F)) i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hy i, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    _ = x := (b.baseChange (AlgebraicClosure F)).linearCombination_repr x

variable [NumberField E]

/-- The embedding of finite-extension idèles into geometric adelic units. -/
def upIdele : Ideles E →* (GeometricAdeles F)ˣ :=
  Units.map ((upTensor E).toMonoidHom.comp
    (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom)

theorem upIdele_injective : Function.Injective (upIdele E) := fun _ _ e =>
  Units.ext ((numberFieldAdeleTensorEquiv F E).symm.injective
    (upTensor_injective E (congrArg Units.val e)))

theorem exists_upIdele (x : (GeometricAdeles F)ˣ)
    (h : ∀ σ ∈ E.fixingSubgroup, actUnits σ x = x) : ∃ y, upIdele E y = x := by
  obtain ⟨y, hy⟩ := exists_upTensor E x.val (fun σ hσ => congrArg Units.val (h σ hσ))
  obtain ⟨w, hw⟩ := exists_upTensor E (x⁻¹).val (fun σ hσ => by
    change (actUnits σ x⁻¹).val = _
    rw [map_inv, h σ hσ])
  have he : y * w = 1 := upTensor_injective E (by rw [map_mul, hy, hw, Units.mul_inv]; exact (upTensor E).map_one.symm)
  let a : (E ⊗[F] Adeles F)ˣ := ⟨y, w, he, (mul_comm w y).trans he⟩
  refine ⟨Units.map (numberFieldAdeleTensorEquiv F E).toAlgHom.toMonoidHom a, Units.ext ?_⟩
  change upTensor E ((numberFieldAdeleTensorEquiv F E).symm (numberFieldAdeleTensorEquiv F E y)) = _
  rw [AlgEquiv.symm_apply_apply, hy]

theorem upIdele_equivariant (σ : Γ) (g : Gal(E/F))
    (hg : ∀ a : E, (g a).val = σ a) (y : Ideles E) :
    upIdele E (ideleEquiv g.toRingEquiv y) = actUnits σ (upIdele E y) := by
  apply Units.ext
  let e := numberFieldAdeleTensorEquiv F E
  change upTensor E (e.symm (adeleEquiv g.toRingEquiv y.val)) = act σ (upTensor E (e.symm y.val))
  rw [← AdeleGalois.ringEquiv_eq_adeleEquiv]
  obtain ⟨b, hb⟩ := e.surjective y.val
  rw [← hb, AlgEquiv.symm_apply_apply]
  clear hb
  induction b using TensorProduct.inductionOn with
  | tmul a x =>
    rw [AdeleGalois.ringEquiv_tensor, AlgEquiv.symm_apply_apply]
    change (g a).val ⊗ₜ[F] x = σ a ⊗ₜ[F] x
    rw [hg]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]

end Extension

section Subgroup

variable (H : Subgroup Gal(AlgebraicClosure F/F))
  (z : Gal(AlgebraicClosure F/F) → (GeometricAdeles F)ˣ)
  (hz : ∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g * actUnits g (z h))
  (E : IntermediateField F (AlgebraicClosure F)) [IsGalois F E]
  (hE : E.fixingSubgroup ≤ H) (h1 : ∀ g ∈ E.fixingSubgroup, z g = 1)

include hz hE h1 in
theorem constant_on_fibres {g h : Γ} (hg : g ∈ H)
    (e : g.restrictNormal E = h.restrictNormal E) : z g = z h := by
  have hk : g⁻¹ * h ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
    exact inv_mul_eq_one.mpr e
  have ha := hz g hg _ (hE hk)
  rw [mul_inv_cancel_left, h1 _ hk, map_one, mul_one] at ha
  exact ha.symm

variable [NumberField E]

include hz hE h1 in
theorem exists_idele_at (g : Γ) (hg : g ∈ H) : ∃ y, upIdele E y = z g := by
  apply exists_upIdele
  intro h hh
  have e : (h * g).restrictNormal E = g.restrictNormal E := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker] at hh
    change AlgEquiv.restrictNormalHom E (h * g) = _
    rw [map_mul, hh, one_mul]
    rfl
  have ha := constant_on_fibres H z hz E hE h1 (H.mul_mem (hE hh) hg) e
  rwa [hz h (hE hh) g hg, h1 h hh, one_mul] at ha

set_option maxHeartbeats 800000 in
include hz hE h1 in
theorem coboundary_of_finite_level : ∃ a, ∀ g ∈ H, z g = actUnits g a / a := by
  let ρ : Γ →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  let K := IntermediateField.fixedField (H.map ρ)
  have hK : K.fixingSubgroup = H.map ρ := IntermediateField.fixingSubgroup_fixedField _
  have : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
  have : NumberField K := NumberField.of_module_finite F K
  have hs (τ : Gal(E/K)) : ∃ σ ∈ H, ρ σ = τ.restrictScalars F := by
    change τ.restrictScalars F ∈ H.map ρ
    rw [← hK]
    exact (K.fixingSubgroupEquiv.symm τ).property
  choose s hs he using hs
  choose w hw using fun τ => exists_idele_at H z hz E hE h1 (s τ) (hs τ)
  have equiv (τ : Gal(E/K)) (b : Ideles E) :
      upIdele E (ideleEquiv τ.toRingEquiv b) = actUnits (s τ) (upIdele E b) := by
    apply upIdele_equivariant E (s τ) (τ.restrictScalars F)
    rw [← he]
    intro x
    exact AlgEquiv.restrictNormal_commutes (s τ) E x
  have hw' (τ ν : Gal(E/K)) : w (τ * ν) = w τ * ideleEquiv τ.toRingEquiv (w ν) := by
    apply upIdele_injective E
    rw [hw, map_mul, equiv, hw, hw, ← hz _ (hs τ) _ (hs ν)]
    apply constant_on_fibres H z hz E hE h1 (hs _)
    change ρ _ = ρ _
    rw [map_mul, he, he, he]
    rfl
  obtain ⟨b, hb⟩ := idele_coboundary w hw'
  refine ⟨upIdele E b, fun g hg => ?_⟩
  have hg' : ρ g ∈ K.fixingSubgroup := hK.symm ▸ Subgroup.mem_map_of_mem ρ hg
  let τ := K.fixingSubgroupEquiv ⟨ρ g, hg'⟩
  have et : ρ g = τ.restrictScalars F := rfl
  have eg : z g = z (s τ) := constant_on_fibres H z hz E hE h1 hg (et.trans (he τ).symm)
  rw [eg, ← hw, hb, map_div]
  congr 1
  apply upIdele_equivariant E g (τ.restrictScalars F)
  rw [← et]
  exact fun x => AlgEquiv.restrictNormal_commutes g E x

end Subgroup

/-- A crossed homomorphism on a subgroup which vanishes on an open neighborhood
of the identity contained in the subgroup is principal on that subgroup. -/
theorem exists_unit_coboundary (H : Subgroup Γ) (z : Γ → (GeometricAdeles F)ˣ)
    (hz : ∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g * actUnits g (z h))
    {V : Set Γ} (ho : IsOpen V) (hv : (1 : Γ) ∈ V) (hV : ∀ g ∈ V, g ∈ H ∧ z g = 1) :
    ∃ a, ∀ g ∈ H, z g = actUnits g a / a := by
  obtain ⟨E, hfin, hnormal, he⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) V).mp (ho.mem_nhds hv)
  have : NumberField E := NumberField.of_module_finite F E
  have : IsGalois F E := {}
  exact coboundary_of_finite_level H z hz E (fun g hg => (hV g (he hg)).1)
    (fun g hg => (hV g (he hg)).2)

end Langlands.Endoscopy.Rigid.Global.GeometricAdeles
