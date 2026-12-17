import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness
import Langlands.Representation.RealReductive.HighestWeightTensorSeparation
import Langlands.Representation.RealReductive.KTypeDifferential
import Langlands.Representation.RealReductive.CompactCartanShiftSpectrum
import Langlands.Representation.RealReductive.TensorAnnihilatorTransfer

/-! # Central characters on the first factor of a tensor translation -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open UniversalEnvelopingAlgebra
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
open private exists_simultaneous_eigenvector from
  Langlands.Representation.RealReductive.GeneralizedCentralCharacterDecomposition
open private tensorBasisCoord_map from
  Langlands.Representation.RealReductive.TensorAnnihilatorTransfer

section
variable {L V E F : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F]
local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

/-- The subspace on which the center acts by the indicated scalars. -/
def centralEigenvectors (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Z → ℂ) : Submodule ℂ V where
  carrier := {x | ∀ z : Z, lift ℂ d (z : U) x = χ z • x}
  zero_mem' := fun z => by simp
  add_mem' := fun hx hy z => by rw [map_add, hx, hy, smul_add]
  smul_mem' := fun a _ hx z => by rw [map_smul, hx, smul_comm]

theorem centralEigenvectors_le (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Z → ℂ) :
    centralEigenvectors d χ ≤ generalizedEigenspace d χ := by
  intro x hx
  apply mem_generalizedEigenspace.mpr
  intro z
  exact ⟨1, by rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, sub_eq_zero]; exact hx z⟩

/-- The Lie action on the simultaneous central eigenspace. -/
def centralEigenLieAction (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Z → ℂ) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (centralEigenvectors d χ) :=
  restrictLieHom d _ fun Y x hx z => by rw [lift_center_commutes_lie, hx z, map_smul]

private theorem center_rTensor_commutes (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (z w : Z) : Commute ((lift ℂ d z.val).rTensor F) ((lift ℂ d w.val).rTensor F) := by
  have h := congrArg (lift ℂ d) ((Subalgebra.mem_center_iff.mp w.property) z.val)
  simp only [map_mul] at h
  apply LinearMap.ext
  intro x
  change ((lift ℂ d z.val).rTensor F) (((lift ℂ d w.val).rTensor F) x) =
    ((lift ℂ d w.val).rTensor F) (((lift ℂ d z.val).rTensor F) x)
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp only [LinearMap.rTensor_tmul, ← Module.End.mul_apply, h]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem finite_center_rTensor_orbit (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hfin : ∀ x, FiniteDimensional ℂ (envelopingCenterOrbitSpan d x)) (v : V ⊗[ℂ] F) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun z : Z => (lift ℂ d z.val).rTensor F v)) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    let f : V →ₗ[ℂ] V ⊗[ℂ] F := (TensorProduct.mk ℂ V F).flip y
    let := hfin x
    apply Submodule.finiteDimensional_of_le (S₂ := (envelopingCenterOrbitSpan d x).map f)
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact ⟨_, Submodule.subset_span ⟨z,rfl⟩, (LinearMap.rTensor_tmul F (lift ℂ d z.val) y x).symm⟩
  | add x y hx hy =>
    let W (v : V ⊗[ℂ] F) := Submodule.span ℂ (Set.range fun z : Z => (lift ℂ d z.val).rTensor F v)
    let : FiniteDimensional ℂ (W x) := hx
    let : FiniteDimensional ℂ (W y) := hy
    apply Submodule.finiteDimensional_of_le (S₂ := W x ⊔ W y)
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    change (lift ℂ d z.val).rTensor F (x + y) ∈ W x ⊔ W y
    rw [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨z,rfl⟩) (Submodule.subset_span ⟨z,rfl⟩)

private theorem exists_centralEigenvector_rTensor (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hfin : ∀ x, FiniteDimensional ℂ (envelopingCenterOrbitSpan d x))
    (M : Submodule ℂ (V ⊗[ℂ] F)) (hne : M ≠ ⊥)
    (hstable : ∀ z : Z, Set.MapsTo ((lift ℂ d z.val).rTensor F) M M) :
    ∃ (χ : Z → ℂ) (x : V ⊗[ℂ] F), x ∈ M ∧ x ≠ 0 ∧
      ∀ z : Z, (lift ℂ d z.val).rTensor F x = χ z • x := by
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let T (z : Z) : Module.End ℂ (V ⊗[ℂ] F) := (lift ℂ d z.val).rTensor F
  let W := Submodule.span ℂ (Set.range fun z : Z => T z v)
  have hW : W ≤ M := Submodule.span_le.mpr (by rintro _ ⟨z,rfl⟩; exact hstable z hv)
  have hvW : v ∈ W := by
    refine Submodule.subset_span ⟨1, ?_⟩
    have hone (x : V ⊗[ℂ] F) : T 1 x = x := by
      induction x using TensorProduct.inductionOn with
      | tmul x y => simp [T]
      | add x y hx hy => rw [map_add, hx, hy]
    exact hone v
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (fun h => hv0 (by simpa [h] using hvW))
  let : FiniteDimensional ℂ W := finite_center_rTensor_orbit d hfin v
  have hstab (z : Z) : Set.MapsTo (T z) W W := by
    intro x hx
    change T z x ∈ W
    rw [← Submodule.mem_comap]
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨w,rfl⟩
    change T z (T w v) ∈ W
    refine Submodule.subset_span ⟨z*w, ?_⟩
    have hmul (x : V ⊗[ℂ] F) : T (z*w) x = T z (T w x) := by
      induction x using TensorProduct.inductionOn with
      | tmul x y => simp only [T, Subalgebra.coe_mul, map_mul, LinearMap.rTensor_tmul, Module.End.mul_apply]
      | add x y hx hy => simp only [map_add,hx,hy]
    exact hmul v
  obtain ⟨x,hx,h⟩ := exists_simultaneous_eigenvector (fun z => (T z).restrict (hstab z))
    (fun z w => LinearMap.restrict_commute (center_rTensor_commutes d z w) _ _)
  choose χ he using h
  exact ⟨χ, x, hW x.property, fun h => hx (Subtype.ext h), fun z => congrArg Subtype.val (he z)⟩

private theorem tensor_centralEigenvectors_range (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (γ : Z → ℂ) {x : V ⊗[ℂ] F} (hx : ∀ z : Z, (lift ℂ d z.val).rTensor F x = γ z • x) :
    ∃ y, (centralEigenvectors d γ).subtype.rTensor F y = x := by
  classical
  let b := Module.Free.chooseBasis ℂ F
  let c := TensorProduct.equivFinsuppOfBasisRight b x
  have hc (i) : c i ∈ centralEigenvectors d γ := by
    intro z
    have he := tensorBasisCoord_map b (lift ℂ d z.val) x i
    change TensorProduct.equivFinsuppOfBasisRight b ((lift ℂ d z.val).rTensor F x) i =
      lift ℂ d z.val (c i) at he
    rw [← he, hx, map_smul, Finsupp.smul_apply]
  refine ⟨∑ i ∈ c.support, (⟨c i, hc i⟩ : centralEigenvectors d γ) ⊗ₜ[ℂ] b i, ?_⟩
  rw [map_sum]
  simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply]
  simpa only [c, TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum] using
    (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply x

private theorem rTensor_lift (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (e : L →ₗ⁅ℂ⁆ Module.End ℂ E)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (f : V →ₗ[ℂ] E) (hf : ∀ Y x, f (d Y x) = e Y (f x))
    (z : Z) (x : V ⊗[ℂ] F) :
    f.rTensor F (lift ℂ (tensorLieAction d dF) z.val x) =
      lift ℂ (tensorLieAction e dF) z.val (f.rTensor F x) := by
  refine lift_apply_map_of_intertwines _ _ _ ?_ _ _
  intro Y v
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp only [tensorLieAction_tmul, LinearMap.rTensor_tmul, map_add, hf]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An injective Lie intertwiner detects the generalized central character of a vector. -/
theorem mem_generalizedEigenspace_of_map_mem {d : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    {e : L →ₗ⁅ℂ⁆ Module.End ℂ E} (f : V →ₗ[ℂ] E) (hf : Function.Injective f)
    (h : ∀ (z : Z) x, f (lift ℂ d z.val x) = lift ℂ e z.val (f x))
    {χ : Z → ℂ} {x : V} (hx : f x ∈ generalizedEigenspace e χ) :
    x ∈ generalizedEigenspace d χ := by
  apply mem_generalizedEigenspace.mpr
  intro z
  obtain ⟨n, hn⟩ := mem_generalizedEigenspace.mp hx z
  refine ⟨n, hf ?_⟩
  rw [map_zero, ← hn]
  clear hn hx
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.sub_apply, map_sub, h, LinearMap.smul_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.one_apply, map_smul, ih]

private theorem projection_eq_of_eigenvectors (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hfin : ∀ x, FiniteDimensional ℂ (envelopingCenterOrbitSpan d x)) (ψ : Z → ℂ)
    (y : centralEigenvectors d ψ ⊗[ℂ] F) :
    (generalizedEigenspace d ψ).subtype.rTensor F
      ((generalizedEigenspaceProjection ψ hfin).rTensor F ((centralEigenvectors d ψ).subtype.rTensor F y)) =
      (centralEigenvectors d ψ).subtype.rTensor F y := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply]
    have h := generalizedEigenspaceProjection_subtype ψ hfin
      ⟨x.val, centralEigenvectors_le d ψ x.property⟩
    exact congrArg (fun t : generalizedEigenspace d ψ => t.val ⊗ₜ[ℂ] y) h

private theorem translated_projection_kernel_eq_bot (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F) (hfin : ∀ x, FiniteDimensional ℂ (envelopingCenterOrbitSpan d x))
    (ψ χ : Z → ℂ) (e : L →ₗ⁅ℂ⁆ Module.End ℂ (generalizedEigenspace d ψ))
    (hp : ∀ Y x, generalizedEigenspaceProjection ψ hfin (d Y x) =
      e Y (generalizedEigenspaceProjection ψ hfin x))
    (hunique : ∀ γ : Z →ₐ[ℂ] ℂ, generalizedEigenspace d γ ≠ ⊥ →
      generalizedEigenspace (tensorLieAction (centralEigenLieAction d γ) dF) χ ≠ ⊥ →
      (γ : Z → ℂ) = ψ) :
    generalizedEigenspace (tensorLieAction d dF) χ ⊓
      LinearMap.ker ((generalizedEigenspaceProjection ψ hfin).rTensor F) = ⊥ := by
  let p := generalizedEigenspaceProjection ψ hfin
  by_contra hn
  have hstable (z : Z) : Set.MapsTo ((lift ℂ d z.val).rTensor F)
      (↑(generalizedEigenspace (tensorLieAction d dF) χ ⊓ (p.rTensor F).ker) : Set _)
      (↑(generalizedEigenspace (tensorLieAction d dF) χ ⊓ (p.rTensor F).ker) : Set _) := by
    rintro x ⟨hx,hk⟩
    refine ⟨mapsTo_generalizedEigenspace_of_center_intertwines χ _
      (rTensor_lift d d dF (lift ℂ d z.val) (lift_center_commutes_lie d z)) hx, ?_⟩
    have he (y : V ⊗[ℂ] F) : p.rTensor F ((lift ℂ d z.val).rTensor F y) =
        (lift ℂ e z.val).rTensor F (p.rTensor F y) := by
      induction y using TensorProduct.inductionOn with
      | tmul v f =>
        simp only [LinearMap.rTensor_tmul, lift_apply_map_of_intertwines d e p hp]
      | add x y hx hy => simp only [map_add, hx, hy]
    change p.rTensor F x = 0 at hk
    exact LinearMap.mem_ker.mpr ((he x).trans (by rw [hk, map_zero]))
  obtain ⟨φ, x, ⟨hx, hk⟩, hx₀, hφ⟩ := exists_centralEigenvector_rTensor d hfin _ hn hstable
  have hne : generalizedEigenspace d φ ≠ ⊥ := by
    obtain ⟨y,rfl⟩ := tensor_centralEigenvectors_range d φ hφ
    intro h
    have hs : (centralEigenvectors d φ).subtype = 0 := by
      ext v
      exact (Submodule.mem_bot ℂ).mp (h ▸ centralEigenvectors_le d φ v.property)
    apply hx₀
    rw [hs]
    clear hx hk hx₀ hφ
    induction y using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  obtain ⟨γ,hγ⟩ := exists_algHom_of_generalizedEigenspace_ne_bot d hne hfin
  have hγφ : (γ : Z → ℂ) = φ := funext hγ
  have he : φ = ψ := by
    rw [← hγφ] at hne hφ ⊢
    apply hunique γ hne
    obtain ⟨y,hy⟩ := tensor_centralEigenvectors_range d γ hφ
    have hy' : y ∈ generalizedEigenspace (tensorLieAction (centralEigenLieAction d γ) dF) χ :=
      mem_generalizedEigenspace_of_map_mem ((centralEigenvectors d γ).subtype.rTensor F)
        (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))
        (rTensor_lift _ d dF _ (fun _ _ => rfl)) (by rw [hy]; exact hx)
    intro h
    have hzero := (Submodule.mem_bot ℂ).mp (h ▸ hy')
    exact hx₀ (hy.symm.trans (by rw [hzero, map_zero]))
  rw [he] at hφ
  obtain ⟨y,hy⟩ := tensor_centralEigenvectors_range d ψ hφ
  have h := projection_eq_of_eigenvectors d hfin ψ y
  rw [hy, LinearMap.mem_ker.mp hk, map_zero] at h
  exact hx₀ h.symm

end

universe u v w s i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace GKModule

/-- If only the ordinary eigenspace at `ψ` can contribute to the block at `χ`,
projecting the first factor to its generalized `ψ`-block preserves the translation. -/
theorem translation_equivalent_of_unique_predecessor (X : GKModule.{u,v,w} R)
    (F : GKModule.{u,v,s} R) (hI : R.IsInnerType)
    (hfin : ∀ x, IsEnvelopingCenterFinite R X.lieAction x) (ψ χ : R.envelopingCenter → ℂ)
    (hunique : ∀ γ : R.envelopingCenter →ₐ[ℂ] ℂ, generalizedEigenspace X.lieAction γ ≠ ⊥ →
      generalizedEigenspace (tensorLieAction (centralEigenLieAction X.lieAction γ) F.lieAction) χ ≠ ⊥ →
      (γ : R.envelopingCenter → ℂ) = ψ) :
    (X.translation F χ hI).IsEquivalent ((X.generalizedCentralBlock ψ hI).translation F χ hI) := by
  let Y := X.generalizedCentralBlock ψ hI
  let p := generalizedEigenspaceProjection ψ hfin
  have hp : X.IsIntertwiner Y p := X.isIntertwiner_generalizedEigenspaceProjection ψ hI hfin
  have hj : Y.IsIntertwiner X (generalizedEigenspace X.lieAction ψ).subtype :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let P := translationMap F χ hI hp
  have hinj : Function.Injective P := by
    have hk := translated_projection_kernel_eq_bot X.lieAction F.lieAction hfin ψ χ Y.lieAction hp.2 hunique
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply (Submodule.mem_bot ℂ).mp
    rw [← hk]
    exact ⟨Submodule.sub_mem _ x.property y.property, LinearMap.mem_ker.mpr
      ((map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Subtype.val h)))⟩
  have hsurj : Function.Surjective P := by
    intro y
    refine ⟨translationMap F χ hI hj y, Subtype.ext ?_⟩
    have h (v : Y.Space ⊗[ℂ] F.Space) :
        p.rTensor F.Space ((generalizedEigenspace X.lieAction ψ).subtype.rTensor F.Space v) = v := by
      induction v using TensorProduct.inductionOn with
      | tmul x y =>
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
        exact congrArg (fun t : Y.Space => t ⊗ₜ[ℂ] y) (generalizedEigenspaceProjection_subtype ψ hfin x)
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    exact h y.val
  exact ⟨LinearEquiv.ofBijective P ⟨hinj, hsurj⟩, isIntertwiner_translationMap F χ hI hp⟩

variable {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
    {lam μ ν : t →ₗ[ℝ] ℂ}

/-- When both the first module and the tensor weights are bounded below by
positive-root shifts, the target character at a dominant imaginary parameter
can only come from the lowest central character of the first module. -/
theorem translation_equivalent_of_positiveRootShiftSpectrum (X : GKModule.{u,v,w} R)
    (F : GKModule.{u,v,s} R) [FiniteDimensional ℂ F.Space] (hI : R.IsInnerType)
    (hfin : ∀ x, IsEnvelopingCenterFinite R X.lieAction x)
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (him : ∀ x, (lam x).re = 0) (hd : R.IsDominant t Δ lam)
    (hX : R.HasPositiveRootShiftSpectrum ht hΔ (lam + μ) X.lieAction)
    (hF : R.HasPositiveRootShiftWeights Δ (-μ) F.lieAction) :
    (X.translation F (R.compactCartanCentralCharacter ht hΔ lam) hI).IsEquivalent
      ((X.generalizedCentralBlock (R.compactCartanCentralCharacter ht hΔ (lam + μ)) hI).translation
        F (R.compactCartanCentralCharacter ht hΔ lam) hI) := by
  apply translation_equivalent_of_unique_predecessor X F hI hfin
  intro γ hγ hfinal
  obtain ⟨a,ha,hga⟩ := hX γ hγ
  have hs : HasSpecifiedInfinitesimalCharacter R (centralEigenLieAction X.lieAction γ)
      (R.compactCartanCentralCharacter ht hΔ (lam + a.sum + μ)) := by
    rw [add_right_comm, ← hga]
    intro z
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [Module.algebraMap_end_apply]
    unfold centralEigenLieAction
    erw [coe_lift_restrictLieHom_apply]
    exact x.property z
  obtain ⟨b,hb,hgb⟩ := R.hasPositiveRootShiftSpectrum_of_centralAction ht hΔ (lam + a.sum) μ
    _ _ hs hF (R.compactCartanCentralCharacter ht hΔ lam) hfinal
  have hroot (α) (h : α ∈ a ++ b) : α ∈ Δ :=
    (List.mem_append.mp h).elim (ha α) (hb α)
  have hn := R.eq_nil_of_traceCasimir_eq_of_add_sum_positive ht hΔ him hd hroot (by
    rw [List.sum_append, ← add_assoc, ← hgb])
  rw [(List.append_eq_nil_iff.mp hn).1, List.sum_nil, add_zero] at hga
  rw [hga]

/-- Translating down in two steps is equivalent to projecting once after both
tensors. The intermediate parameter need not be regular. -/
theorem translation_translation_equivalent (X : GKModule.{u,v,w} R)
    (E : GKModule.{u,v,i} R)
    (F : GKModule.{u,v,s} R) [FiniteDimensional ℂ E.Space] [FiniteDimensional ℂ F.Space]
    (hI : R.IsInnerType) (hadm : X.IsAdmissible)
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (him : ∀ x, (lam x).re = 0) (hd : R.IsDominant t Δ lam)
    (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction
      (R.compactCartanCentralCharacter ht hΔ (lam + μ + ν)))
    (hE : R.HasPositiveRootShiftWeights Δ (-ν) E.lieAction)
    (hF : R.HasPositiveRootShiftWeights Δ (-μ) F.lieAction) :
    ((X.translation E (R.compactCartanCentralCharacter ht hΔ (lam + μ)) hI).translation
      F (R.compactCartanCentralCharacter ht hΔ lam) hI).IsEquivalent
      ((X.tensor E).translation F (R.compactCartanCentralCharacter ht hΔ lam) hI) := by
  have hfin := isEnvelopingCenterFinite_of_admissible R (X.tensor E).compatible
    (isAdmissibleGKModule_tensor hadm E.compatible.2.1)
    (fun k z hz => innerTypeEnvelopingCenter A G R hI (k : G) z hz)
  have hspec := R.hasPositiveRootShiftSpectrum_of_centralAction ht hΔ (lam + μ) ν _ _ hX hE
  exact ((X.tensor E).translation_equivalent_of_positiveRootShiftSpectrum F hI hfin ht hΔ
    him hd hspec hF).symm

end GKModule
end Langlands.RealReductive
