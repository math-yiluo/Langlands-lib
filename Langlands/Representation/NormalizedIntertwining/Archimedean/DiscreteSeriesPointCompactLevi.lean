import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviSliceSpan
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer

/-!
# Compact Levi actions on slice coefficients

Translation by the compact Levi acts locally finitely, with weakly continuous
orbit maps, on the products of the block `K`-finite spaces.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

theorem compactSpace_leviCompact (B : BlockShape N) : CompactSpace (leviCompact F B) := by
  apply isCompact_iff_compactSpace.mp
  have h : (leviCompact F B : Set (B.Levi F)) =
      {m | ∀ i, m i ∈ unitaryCompact F (B.size i)} := by
    ext m
    simp [leviCompact, Subgroup.mem_pi]
  rw [h]
  exact isCompact_pi_infinite fun i =>
    isCompact_iff_compactSpace.mpr (compactSpace_unitaryCompact_rclike (F := F) (B.size i))

theorem kFiniteLeviProduct_eq_leviSpan (π : Blocks F B) :
    kFiniteLeviProduct π = leviSpan fun i => (π i).KFinite := by
  unfold kFiniteLeviProduct leviSpan
  congr 1
  ext φ
  exact exists_congr fun v => eq_comm

private theorem finiteDimensional_leviSpan
    (A : ∀ i, Submodule ℂ (GeneralLinear (B.size i) F → ℂ))
    [∀ i, FiniteDimensional ℂ (A i)] : FiniteDimensional ℂ (leviSpan A) := by
  classical
  let d (i : Fin B.length) := Module.finrank ℂ (A i)
  let b (i : Fin B.length) := Module.finBasis ℂ (A i)
  let w (a : ∀ i, Fin (d i)) : B.Levi F → ℂ := prodFun fun i => (b i (a i)).val
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range w)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range w))
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  let c (i : Fin B.length) (j : Fin (d i)) := (b i).repr (v i) j
  have hrepr (i) (m : GeneralLinear (B.size i) F) :
      (v i).val m = ∑ j, c i j * (b i j).val m := by
    have h := congrArg (fun y : A i => y.val m) ((b i).sum_repr (v i)).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h
  have hp : (prodFun fun i => (v i).val) =
      ∑ a : ∀ i, Fin (d i), (∏ i, c i (a i)) • w a := by
    funext m
    simp only [prodFun, hrepr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.prod_mul_distrib
  rw [hp]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private abbrev leviFunctionAction (B : BlockShape N) :
    Representation ℂ (leviCompact F B) (B.Levi F → ℂ) :=
  (Whittaker.rightTranslation ℂ (B.Levi F)).comp (leviCompact F B).subtype

private def leviProductSubrepresentation (π : Blocks F B) :
    Subrepresentation (leviFunctionAction (F := F) B) where
  toSubmodule := kFiniteLeviProduct π
  apply_mem_toSubmodule q φ hφ := by
    rw [kFiniteLeviProduct_eq_leviSpan] at hφ ⊢
    exact translate_mem_leviSpan (fun i v hv =>
      rightTranslation_mem_kFiniteFunctions (π i).space (unitaryCompact F (B.size i))
        (fun k _ f hf => (π i).translate k f hf) hv
        (mem_unitaryCompact_of_mem_leviCompact q.property i)) hφ

/-- Right translation by the compact Levi on the product of the block
`K`-finite coefficient spaces. -/
def compactLeviProductRep (π : Blocks F B) :
    Representation ℂ (leviCompact F B) (kFiniteLeviProduct π) :=
  (leviProductSubrepresentation π).toRepresentation

@[simp]
theorem compactLeviProductRep_apply (π : Blocks F B) (q : leviCompact F B)
    (v : kFiniteLeviProduct π) (m : B.Levi F) :
    (compactLeviProductRep π q v).val m = v.val (m * q.val) := rfl

private theorem leviFunction_finite_of_mem (π : Blocks F B) {v : B.Levi F → ℂ}
    (hv : v ∈ kFiniteLeviProduct π) :
    FiniteVectors.IsFiniteVector (leviFunctionAction (F := F) B) v := by
  rw [kFiniteLeviProduct_eq_leviSpan] at hv
  refine leviSpan_induction (p := FiniteVectors.IsFiniteVector (leviFunctionAction (F := F) B))
    (fun w hw => ?_) (FiniteVectors.isFiniteVector_zero _) (fun _ _ hp hq => hp.add hq)
    (fun a _ hp => hp.smul a) hv
  let A (i : Fin B.length) := Submodule.span ℂ (Set.range fun k : unitaryCompact F (B.size i) =>
    Whittaker.rightTranslation ℂ (GeneralLinear (B.size i) F) k.val (w i))
  have : ∀ i, FiniteDimensional ℂ (A i) := fun i =>
    (mem_kFiniteVectors_iff _ _ _).mp (hw i).2
  have := finiteDimensional_leviSpan A
  apply Submodule.finiteDimensional_of_le (S₂ := leviSpan A)
  apply Submodule.span_le.mpr
  rintro _ ⟨q, rfl⟩
  change (fun m => prodFun w (m * q.val)) ∈ leviSpan A
  rw [prodFun_translate]
  exact prodFun_mem_leviSpan fun i =>
    Submodule.subset_span ⟨⟨q.val i, mem_unitaryCompact_of_mem_leviCompact q.property i⟩, rfl⟩

/-- Local finiteness and weak continuity of the compact Levi action. -/
def CompactLeviProductActionStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ v, FiniteDimensional ℂ (FiniteVectors.orbitSpan (compactLeviProductRep π) v)) ∧
      ∀ (ℓ : kFiniteLeviProduct π →ₗ[ℂ] ℂ) (v : kFiniteLeviProduct π),
        Continuous fun q => ℓ (compactLeviProductRep π q v)

theorem compactLeviProductAction : CompactLeviProductActionStatement := by
  intro F _ N B π
  let j : (compactLeviProductRep π).IntertwiningMap (leviFunctionAction (F := F) B) :=
    (kFiniteLeviProduct π).subtype.intertwiningMap_of_isIntertwiningMap _ _ (by intros; rfl)
  have hfin (v : kFiniteLeviProduct π) :
      FiniteDimensional ℂ (FiniteVectors.orbitSpan (compactLeviProductRep π) v) :=
    (FiniteVectors.isFiniteVector_map_iff j Subtype.val_injective v).mp
      (leviFunction_finite_of_mem π v.property)
  refine ⟨hfin, fun ℓ v => ?_⟩
  have := hfin v
  let ev (m : B.Levi F) := (LinearMap.proj m).comp (kFiniteLeviProduct π).subtype
  obtain ⟨r, p, a, h⟩ := exists_sum_of_separating ev
    (FiniteVectors.orbitSpan (compactLeviProductRep π) v)
    (fun u _ hu => Subtype.ext (funext hu)) ℓ
  have hEq : (fun q => ℓ (compactLeviProductRep π q v)) =
      fun q => ∑ i : Fin r, a i * v.val (p i * q.val) :=
    funext fun q => h _ (FiniteVectors.action_mem_orbitSpan _ q v)
  rw [hEq]
  have hmem : v.val ∈ leviProduct π := by
    rw [leviProduct_eq_leviSpan]
    exact leviSpan_mono (fun _ => inf_le_left) ((kFiniteLeviProduct_eq_leviSpan π).le v.property)
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_of_mem_leviProduct hmem).comp
      (continuous_const.mul continuous_subtype_val))

end Langlands.NormalizedIntertwining.Archimedean
