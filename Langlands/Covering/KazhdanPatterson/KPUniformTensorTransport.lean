import Langlands.Covering.KazhdanPatterson.KPUniformTensorReversal
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-! # Permuting the blocks of uniform metaplectic tensor products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open Aubert.General (conjugationEquiv conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

section Ratio

variable {G L : Type*} [Group G] [Group L] {A : Type uA} [CommGroup A]
  {γ : CentralTwoCocycle G A} {σ : CentralTwoCocycle L A}
  (f g : γ.Extension →* σ.Extension)
  (hproj : ∀ x, projection σ (f x) = projection σ (g x))

private def extensionHomRatio : γ.Extension →* A where
  toFun x := (f x).left / (g x).left
  map_one' := by simp
  map_mul' x y := by
    change (f (x * y)).left / (g (x * y)).left =
      ((f x).left / (g x).left) * ((f y).left / (g y).left)
    rw [map_mul, map_mul]
    change ((f x).left * (f y).left * σ ((f x).right, (f y).right)) /
      ((g x).left * (g y).left * σ ((g x).right, (g y).right)) = _
    have hx : (f x).right = (g x).right := hproj x
    have hy : (f y).right = (g y).right := hproj y
    rw [hx, hy, mul_div_mul_right_eq_div, div_mul_div_comm]

variable (hcoeff : ∀ a, f (inl γ a) = g (inl γ a))

include hcoeff in
private theorem extensionHomRatio_inl (a : A) :
    extensionHomRatio f g hproj (inl γ a) = 1 :=
  div_eq_one.mpr (congrArg NormalizedTwoCocycle.Extension.left (hcoeff a))

private def extensionBaseCharacter : G →* A where
  toFun x := extensionHomRatio f g hproj (sectionMap γ x)
  map_one' := map_one (extensionHomRatio f g hproj)
  map_mul' x y := by
    rw [← map_mul, NormalizedTwoCocycle.Extension.sectionMap_mul, map_mul,
      extensionHomRatio_inl f g hproj hcoeff, one_mul]

private theorem extensionBaseCharacter_projection (x : γ.Extension) :
    extensionBaseCharacter f g hproj hcoeff (projection γ x) =
      extensionHomRatio f g hproj x := by
  change extensionHomRatio f g hproj (sectionMap γ x.right) = _
  conv_rhs => rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap γ x]
  rw [map_mul, extensionHomRatio_inl f g hproj hcoeff, one_mul]

end Ratio

private theorem perm_mulSingle {l : ℕ} {H : Type*} [One H] (e : Equiv.Perm (Fin l))
    (i j : Fin l) (x : H) :
    Pi.mulSingle (M := fun _ : Fin l => H) i x (e j) =
      Pi.mulSingle (M := fun _ : Fin l => H) (e.symm i) x j := by
  by_cases hj : j = e.symm i
  · subst j
    rw [Equiv.apply_symm_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · have hj' : e j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
    rw [Pi.mulSingle_eq_of_ne hj', Pi.mulSingle_eq_of_ne hj]

section Permutation

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {l r : ℕ} (hr : 0 < r)

local notation "B" => BlockShape.uniform l r hr

/-- In a uniform shape, conjugation by the canonical block reordering matrix of `e` sends a
block diagonal matrix with blocks `x i` to the block diagonal matrix with blocks `x (e i)`. -/
theorem uniform_blockPermutation_conj_leviEmbedding (e : Equiv.Perm (Fin (B).length))
    (x : (B).Levi F) :
    MulAut.conj (permutation (l * r) F ((B).blockPermutation e)) ((B).leviEmbedding F x) =
      (B).leviEmbedding F (fun i => x (e i)) := by
  have hw := CuspidalSupport.conjugatesLevi_blockPermutation (F := F) (B) e
  have h := CuspidalSupport.leviConjugation_embedding (B) ((B).permute e)
    ((B).blockPermutation e) hw x
  have hL : ∀ i, CuspidalSupport.leviConjugation (B) ((B).permute e) ((B).blockPermutation e)
      hw x i = x (e i) :=
    CuspidalSupport.leviConjugation_blockPermutation_apply (B) e hw x
  rw [MulAut.conj_apply, ← h]
  exact congrArg ((B).leviEmbedding F) (funext hL)

private theorem uniform_blockPermutation_conj_mem_levi (e : Equiv.Perm (Fin (B).length))
    (x : GeneralLinear (l * r) F) :
    MulAut.conj (permutation (l * r) F ((B).blockPermutation e)) x ∈ (B).leviSubgroup F ↔
      x ∈ (B).leviSubgroup F := by
  constructor
  · rintro ⟨b, hb⟩
    let b' : (B).Levi F := fun i => b (e.symm i)
    refine ⟨b', (MulAut.conj (permutation (l * r) F ((B).blockPermutation e))).injective ?_⟩
    have he : (fun i : Fin (B).length => b' (e i)) = b := by
      funext i
      change b (e.symm (e i)) = b i
      rw [Equiv.symm_apply_apply]
    exact (uniform_blockPermutation_conj_leviEmbedding hr e b').trans
      ((congrArg ((B).leviEmbedding F) he).trans hb)
  · rintro ⟨b, rfl⟩
    exact ⟨fun i => b (e i), (uniform_blockPermutation_conj_leviEmbedding hr e b).symm⟩

variable (σ : CentralTwoCocycle (GeneralLinear (l * r) F) A)

/-- Every lift of a canonical block reordering matrix normalizes the actual uniform covered
Levi. -/
theorem uniform_permutationLift_leviMembership {e : Equiv.Perm (Fin (B).length)} {g : σ.Extension}
    (hg : projection σ g = permutation (l * r) F ((B).blockPermutation e)) :
    ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ := by
  intro x
  have h (y : σ.Extension) :
      g * y * g⁻¹ ∈ leviPreimage B σ ↔ y ∈ leviPreimage B σ := by
    change projection σ (g * y * g⁻¹) ∈ (B).leviSubgroup F ↔
      projection σ y ∈ (B).leviSubgroup F
    rw [map_mul, map_mul, map_inv, hg]
    exact uniform_blockPermutation_conj_mem_levi hr e (projection σ y)
  have hx := h (g⁻¹ * x * g)
  have he : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  rwa [he] at hx

private theorem uniform_blockPermutation_conj_leviBlockInclusion (e : Equiv.Perm (Fin (B).length))
    (i : Fin (B).length) (x : GeneralLinear r F) :
    MulAut.conj (permutation (l * r) F ((B).blockPermutation e))
        ((B).leviEmbedding F (leviBlockInclusion B i x)) =
      (B).leviEmbedding F (leviBlockInclusion B (e.symm i) x) := by
  rw [uniform_blockPermutation_conj_leviEmbedding hr]
  apply congrArg ((B).leviEmbedding F)
  funext j
  exact perm_mulSingle e i j x

variable (κ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)

private abbrev UniformBlockComparison :=
  NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun _ => κ) H c) σ
    (MonoidHom.id A) ((B).leviEmbedding F)

private def uniformBlockInclusion (m : UniformBlockComparison hr σ κ H c) (i : Fin (B).length) :
    ((κ.pointwiseMul (determinantTwist H c)).Extension) →* σ.Extension := by
  exact (leviPreimage B σ).subtype.comp (coveredLeviBlockInclusion B σ (fun _ => κ) H c m i)

private theorem uniformBlockInclusion_inl (m : UniformBlockComparison hr σ κ H c)
    (i : Fin (B).length) (a : A) :
    uniformBlockInclusion hr σ κ H c m i (inl _ a) = inl σ a := by
  change m.toMonoidHom (twistedBlockInclusion B (fun _ => κ) H c i (inl _ a)) = _
  have h : twistedBlockInclusion B (fun _ => κ) H c i (inl _ a) = inl _ a :=
    NormalizedTwoCocycle.Extension.ext rfl (map_one _)
  rw [h, NormalizedTwoCocycle.MapData.toMonoidHom_inl, MonoidHom.id_apply]

set_option maxHeartbeats 1500000 in
/-- On each determinant-power factor, conjugation by a lift of the canonical reordering matrix
of `e` is the comparison into block `e⁻¹ i`. -/
theorem uniform_permutationLift_coveredLeviBlockInclusion
    (m : UniformBlockComparison hr σ κ H c)
    (k : ℕ) (hk : (k : F) ≠ 0) (hexp : ∀ a : A, a ^ k = 1)
    {e : Equiv.Perm (Fin (B).length)} {g : σ.Extension}
    (hg : projection σ g = permutation (l * r) F ((B).blockPermutation e))
    (i : Fin (B).length) (x : powerFactorPreimage B k (fun _ => κ) H c i) :
    g * (coveredLeviBlockInclusion B σ (fun _ => κ) H c m i x.val).val * g⁻¹ =
      (coveredLeviBlockInclusion B σ (fun _ => κ) H c m (e.symm i) x.val).val := by
  let γ := κ.pointwiseMul (determinantTwist H c)
  let f := (MulAut.conj g).toMonoidHom.comp (uniformBlockInclusion hr σ κ H c m i)
  let f' := uniformBlockInclusion hr σ κ H c m (e.symm i)
  have hproj (y : γ.Extension) : projection σ (f y) = projection σ (f' y) := by
    change projection σ (g * uniformBlockInclusion hr σ κ H c m i y * g⁻¹) =
      (B).leviEmbedding F (leviBlockInclusion B (e.symm i) y.right)
    rw [map_mul, map_mul, map_inv, hg]
    exact uniform_blockPermutation_conj_leviBlockInclusion hr e i y.right
  have hcoeff (a : A) : f (inl γ a) = f' (inl γ a) := by
    change g * uniformBlockInclusion hr σ κ H c m i (inl γ a) * g⁻¹ =
      uniformBlockInclusion hr σ κ H c m (e.symm i) (inl γ a)
    rw [uniformBlockInclusion_inl, uniformBlockInclusion_inl]
    rw [Subgroup.mem_center_iff.mp (σ.inl_mem_center a) g, mul_assoc, mul_inv_cancel, mul_one]
  let χ := extensionBaseCharacter f f' hproj hcoeff
  let ψ : (B).Levi F →* A :=
    χ.comp (Pi.evalMonoidHom (fun _ : Fin (B).length => GeneralLinear r F) i)
  let a : determinantPowerSubgroup k r F := ⟨x.val.right, x.property⟩
  let t : BlockPowerLevi B k F :=
    Pi.mulSingle (M := fun _ : Fin (B).length => determinantPowerSubgroup k r F) i a
  have htest := DFunLike.congr_fun (blockPowerInclusion_character_eq_one B k hk hexp ψ) t
  change χ (t i).val = 1 at htest
  have ht : t i = a :=
    Pi.mulSingle_eq_same (M := fun _ : Fin (B).length => determinantPowerSubgroup k r F) i a
  have hχ : χ a.val = 1 :=
    (congrArg (fun y : determinantPowerSubgroup k r F => χ y.val) ht).symm.trans htest
  have hRatio :=
    (extensionBaseCharacter_projection f f' hproj hcoeff (show γ.Extension from x.val)).symm.trans hχ
  change (f x.val).left / (f' x.val).left = 1 at hRatio
  change f x.val = f' x.val
  exact NormalizedTwoCocycle.Extension.ext (div_eq_one.mp hRatio) (hproj x.val)

set_option maxHeartbeats 1500000 in
/-- On the determinant-power product presentation, a lift of the canonical reordering matrix
of `e` acts by the reindexing `x ↦ x ∘ e`. -/
theorem uniform_permutationLift_powerProjection
    (m : UniformBlockComparison hr σ κ H c)
    (k : ℕ) (hk : (k : F) ≠ 0) (hexp : ∀ a : A, a ^ k = 1) (hl : 0 < l)
    {e : Equiv.Perm (Fin (B).length)} {g : σ.Extension}
    (hg : projection σ g = permutation (l * r) F ((B).blockPermutation e))
    (x : ∀ i, powerFactorPreimage B k (fun _ => κ) H c i) :
    let p := localAmbientPowerPresentation B k (fun _ => κ) H c σ m hexp hl
    g * (coveredLeviPowerEquiv B k σ (p.projection x)).val.val * g⁻¹ =
      (coveredLeviPowerEquiv B k σ (p.projection (fun i => x (e i)))).val.val := by
  let p := localAmbientPowerPresentation B k (fun _ => κ) H c σ m hexp hl
  let ι := (leviPreimage B σ).subtype.comp
    ((coveredLeviPowerSubgroup B k σ).subtype.comp
      ((coveredLeviPowerEquiv B k σ).toMonoidHom.comp p.projection))
  let re := FiniteTensor.reindexGroup
    (fun i => powerFactorPreimage B k (fun _ => κ) H c i) e
  have h : (MulAut.conj g).toMonoidHom.comp ι = ι.comp re.toMonoidHom := by
    apply MonoidHom.pi_ext
    intro i y
    have hreindex (j : Fin (B).length) :
        (Pi.mulSingle i y : ∀ k', powerFactorPreimage B k (fun _ => κ) H c k') (e j) =
          (Pi.mulSingle (e.symm i) y : ∀ k', powerFactorPreimage B k (fun _ => κ) H c k') j := by
      exact perm_mulSingle e i j y
    change g * (coveredLeviPowerEquiv B k σ (p.projection (Pi.mulSingle i y))).val.val * g⁻¹ =
      (coveredLeviPowerEquiv B k σ
        (p.projection (fun j => (Pi.mulSingle i y : ∀ k',
          powerFactorPreimage B k (fun _ => κ) H c k') (e j)))).val.val
    erw [funext hreindex, coveredLeviPowerEquiv_projection_mulSingle,
      coveredLeviPowerEquiv_projection_mulSingle]
    exact uniform_permutationLift_coveredLeviBlockInclusion hr σ κ H c m k hk hexp hg i y
  exact DFunLike.congr_fun h x

end Permutation

private theorem permTensor_symm_apply_action
    {l : ℕ} {H : Type*} [Group H] {V : Fin l → Type uV}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (e : Equiv.Perm (Fin l))
    (ρ : ∀ i, Representation ℂ H (V i)) (x : Fin l → H)
    (w : PiTensorProduct ℂ (fun i : Fin l => V (e i))) :
    let R := (FiniteTensor.reindexEquiv e ρ).toLinearEquiv
    R.symm (FiniteTensor.external (fun i : Fin l => ρ (e i)) x w) =
      FiniteTensor.external ρ (fun i : Fin l => x (e.symm i)) (R.symm w) := by
  let R : PiTensorProduct ℂ V ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin l => V (e i)) :=
    (FiniteTensor.reindexEquiv e ρ).toLinearEquiv
  let re := FiniteTensor.reindexGroup (fun _ : Fin l => H) e
  have hx : re.symm x = fun i => x (e.symm i) := by
    funext i
    have h := FiniteTensor.reindexGroup_symm_apply_image (fun _ : Fin l => H) e x (e.symm i)
    change re.symm x (e (e.symm i)) = x (e.symm i) at h
    rwa [Equiv.apply_symm_apply] at h
  change R.symm (FiniteTensor.external (fun i : Fin l => ρ (e i)) x w) =
    FiniteTensor.external ρ (fun i : Fin l => x (e.symm i)) (R.symm w)
  apply R.injective
  rw [R.apply_symm_apply]
  have h := FiniteTensor.reindexEquiv_apply_action e ρ x (R.symm w)
  change R (FiniteTensor.external ρ (re.symm x) (R.symm w)) =
    FiniteTensor.external (fun i : Fin l => ρ (e i)) x (R (R.symm w)) at h
  rw [hx, R.apply_symm_apply] at h
  exact h.symm

section Tensor

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {l r : ℕ} (hr : 0 < r)

local notation "B" => BlockShape.uniform l r hr

variable (σ : CentralTwoCocycle (GeneralLinear (l * r) F) A)
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)

private theorem uniformPermuteConjugation_of_center {e : Equiv.Perm (Fin (B).length)} {g : σ.Extension}
    (hg : projection σ g = permutation (l * r) F ((B).blockPermutation e)) (z : leviPreimage B σ)
    (hz : z.val ∈ Subgroup.center σ.Extension) :
    letI := D.topology
    letI := D.isTopologicalGroup
    conjugationEquiv g (uniform_permutationLift_leviMembership hr σ hg) z = z := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  apply Subtype.ext
  change g⁻¹ * z.val * g = z.val
  rw [Subgroup.mem_center_iff.mp hz g⁻¹, mul_assoc, inv_mul_cancel, mul_one]

/-- The conjugate of a genuine representation of a uniform covered Levi by a lift of a
canonical block reordering matrix, with the same scalar action on the central coefficients. -/
def uniformPermuteTensorTransport {e : Equiv.Perm (Fin (B).length)} {g : σ.Extension}
    (hg : projection σ g = permutation (l * r) F ((B).blockPermutation e)) :
    letI := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε →
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro τ
  let h := uniform_permutationLift_leviMembership hr σ hg
  refine ⟨(conjugationFunctor g h).obj τ.obj, ?_⟩
  change ∀ a (v : τ.obj), τ.obj.representation
    (conjugationEquiv g h (leviPreimageCoefficientInclusion B σ a)) v = (ε.val a : ℂ) • v
  intro a v
  rw [uniformPermuteConjugation_of_center hr σ D hg _ (σ.inl_mem_center a)]
  exact τ.property a v

/-- The underlying smooth representation of the transported tensor is the conjugate. -/
theorem uniformPermuteTensorTransport_obj {e : Equiv.Perm (Fin (B).length)} {g : σ.Extension}
    (hg : projection σ g = permutation (l * r) F ((B).blockPermutation e))
    (τ : letI := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε) :
    letI := D.topology
    letI := D.isTopologicalGroup
    (uniformPermuteTensorTransport hr σ D ε hg τ).obj =
      (conjugationFunctor g (uniform_permutationLift_leviMembership hr σ hg)).obj τ.obj := rfl

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The conjugate of a metaplectic tensor in a uniform shape by a lift of the canonical
reordering matrix of `e` is a metaplectic tensor of the factors `π (e i)`, with the same ambient
central character. -/
theorem isGenuineMetaplecticTensorProduct_uniformPermute
    {e : Equiv.Perm (Fin (B).length)} {g : σ.Extension}
    (hg : projection σ g = permutation (l * r) F ((B).blockPermutation e))
    (k : ℕ) (hk : (k : F) ≠ 0) (hexp : ∀ a : A, a ^ k = 1) (hl : 0 < l)
    (κ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (D₀ : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun _ => κ) H c) σ
      (MonoidHom.id A) ((B).leviEmbedding F))
    (π : Fin (B).length →
      letI := D₀.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (κ.pointwiseMul (determinantTwist H c))) ε)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : letI := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)
    (hτ : IsGenuineMetaplecticTensorProduct B k σ hk D ε (fun _ => κ) H c m hexp
      (fun _ => D₀) hl π ω τ) :
    IsGenuineMetaplecticTensorProduct B k σ hk D ε (fun _ => κ) H c m hexp
      (fun _ => D₀) hl (fun i => π (e i)) ω (uniformPermuteTensorTransport hr σ D ε hg τ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : TopologicalSpace (κ.pointwiseMul (determinantTwist H c)).Extension := D₀.topology
  let : ∀ j : Fin (B).length, TopologicalSpace (powerFactorPreimage B k (fun _ => κ) H c j) :=
    fun j => powerFactorPreimageTopology B k (fun _ => κ) H c j D₀
  let h := uniform_permutationLift_leviMembership hr σ hg
  let τ' := uniformPermuteTensorTransport hr σ D ε hg τ
  obtain ⟨hirr, hω, f, u, hu⟩ := hτ
  refine ⟨(isIrreducible_conjugationFunctor_obj_iff g h τ.obj).mpr hirr, ?_, ?_⟩
  · change ∀ (z : Subgroup.center σ.Extension) (v : τ.obj),
      τ.obj.representation (conjugationEquiv g h ⟨z.val, center_le_leviPreimage B σ z.property⟩) v =
        (ω z : ℂ) • v
    intro z v
    rw [uniformPermuteConjugation_of_center hr σ D hg _ z.property]
    exact hω z v
  · let V := fun i => (blockPowerRestriction B k ε (fun _ => κ) H c (fun _ => D₀) i).obj (π i)
    let V' := fun i : Fin (B).length => V (e i)
    let T := (coveredLeviPowerTensor B k σ hk D ε (fun _ => κ) H c m hexp
      (fun _ => D₀) hl V).obj
    let T' := (coveredLeviPowerTensor B k σ hk D ε (fun _ => κ) H c m hexp
      (fun _ => D₀) hl V').obj
    let p := localAmbientPowerPresentation B k (fun _ => κ) H c σ m hexp hl
    let Y (x : ∀ i, powerFactorPreimage B k (fun _ => κ) H c i) :=
      coveredLeviPowerEquiv B k σ (p.projection x)
    have hY : Function.Surjective Y := (coveredLeviPowerEquiv B k σ).surjective.comp p.surjective
    let reindex := FiniteTensor.reindexEquiv e (fun i => (V i).obj.representation)
    let R : PiTensorProduct ℂ (fun i => (V i).obj) ≃ₗ[ℂ]
        PiTensorProduct ℂ (fun i => (V' i).obj) := reindex.toLinearEquiv
    have hback (x : ∀ i, powerFactorPreimage B k (fun _ => κ) H c i) :
        conjugationEquiv g h (Y x).val = (Y (fun i => x (e.symm i))).val := by
      apply Subtype.ext
      change g⁻¹ * (Y x).val.val * g = (Y (fun i => x (e.symm i))).val.val
      have hperm := uniform_permutationLift_powerProjection hr σ κ H c m k hk hexp hl hg
        (fun i => x (e.symm i))
      change g * (Y (fun i => x (e.symm i))).val.val * g⁻¹ =
        (Y (fun i => x (e.symm (e i)))).val.val at hperm
      rw [show (fun i => x (e.symm (e i))) = x from
        funext (fun i => by rw [Equiv.symm_apply_apply])] at hperm
      rw [← hperm]
      group
    have hR (x : ∀ i, powerFactorPreimage B k (fun _ => κ) H c i) (w : T') :
        R.symm (T'.representation (Y x) w) =
          T.representation (Y (fun i => x (e.symm i))) (R.symm w) := by
      change R.symm ((coveredLeviPowerTensor B k σ hk D ε (fun _ => κ) H c m hexp
          (fun _ => D₀) hl V').obj.representation (Y x) w) =
        (coveredLeviPowerTensor B k σ hk D ε (fun _ => κ) H c m hexp
          (fun _ => D₀) hl V).obj.representation (Y (fun i => x (e.symm i))) (R.symm w)
      rw [coveredLeviPowerTensor_projection, coveredLeviPowerTensor_projection]
      let S : Subgroup (κ.pointwiseMul (determinantTwist H c)).Extension :=
        (determinantPowerSubgroup k r F).comap (projection _)
      exact permTensor_symm_apply_action (H := S) e (fun i => (V i).obj.representation) x w
    let F' : T'.representation.IntertwiningMap
        ((coveredLeviPowerRestriction B k σ D ε).obj τ').obj.representation :=
      { toLinearMap := (SmoothRep.hom f).toLinearMap.comp R.symm.toLinearMap
        isIntertwining' := fun y => by
          apply LinearMap.ext
          intro w
          obtain ⟨x, rfl⟩ := hY y
          change SmoothRep.hom f (R.symm (T'.representation (Y x) w)) =
            τ.obj.representation (conjugationEquiv g h (Y x).val)
              (SmoothRep.hom f (R.symm w))
          rw [hback, hR]
          exact (SmoothRep.hom f).isIntertwining _ _ (Y (fun i => x (e.symm i))) (R.symm w) }
    have hRu : R.symm (R u) = u := R.symm_apply_apply u
    have hu' : SmoothRep.hom f (R.symm (R u)) ≠ 0 := fun h0 =>
      hu ((congrArg (SmoothRep.hom f) hRu).symm.trans h0)
    exact ⟨SmoothRep.ofHom F', R u, hu'⟩

end Tensor

end Langlands.KazhdanPatterson
