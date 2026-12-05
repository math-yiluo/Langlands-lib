import Langlands.Shimura.Unitary.SimilitudeRestrictionConstituentStatement
import Langlands.Shimura.Unitary.SimilitudeLocalScalarUnitary
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Clifford.CoinductionDescent
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof

/-! # Irreducible constituents of the restriction to the unitary group

The restriction of an irreducible admissible similitude representation to the local unitary
group is admissible and spanned by finitely many irreducible subrepresentations. A nonzero
intertwiner out of this restriction is injective on one of these subrepresentations.
-/

noncomputable section

open NumberField CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.Global.AdelicFunctoriality

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

section Admissibility

variable (p : Langlands.Global.FinitePlace ℚ)

local notation "F" => FiniteCompletion ℚ p
local notation "G" => KottwitzUnramified.LocalPoints D.toSecondKindInvolution p

/-- The unitary restriction of an irreducible admissible local similitude representation
is admissible. -/
theorem isAdmissible_unitaryLocalRestriction {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (hIrr : π.IsIrreducible) (hAdm : IsAdmissible π) :
    IsAdmissible (π.comp (D.unitaryLocalInclusion p)) := by
  have hj := (D.unitaryLocalInclusion_isClosedEmbedding p).continuous
  refine ⟨isSmooth_comp (D.unitaryLocalInclusion p) hj hAdm.1, ?_⟩
  obtain ⟨χ, ⟨hχ, hact⟩, _⟩ := admissibleSchur_centralCharacter π hAdm hIrr
  let scalarCenter : Fˣ →* Subgroup.center G :=
    (D.localScalarSimilitude p).codRestrict _ (D.localScalarSimilitude_mem_center p)
  have hs : Continuous scalarCenter :=
    (D.continuous_localScalarSimilitude p).subtype_mk _
  let χs := χ.comp scalarCenter
  have hker : IsOpen (χs.ker : Set Fˣ) := (hχ.comp_continuous hs).isOpen_fiber 1
  intro K₀
  let P := D.localScalarUnitaryProduct p
  let L : OpenSubgroup G :=
    { toSubgroup := (χs.ker.prod K₀.toSubgroup).map P
      isOpen' := by
        change IsOpen (P '' (χs.ker.prod K₀.toSubgroup : Set _))
        rw [Subgroup.coe_prod]
        exact (D.isOpenMap_localScalarUnitaryProduct p) _ (hker.prod K₀.isOpen) }
  have hle : fixedVectors (π.comp (D.unitaryLocalInclusion p)) K₀.toSubgroup ≤
      fixedVectors π L.toSubgroup := by
    intro v hv
    change ∀ x : L, π (x : G) v = v
    intro x
    obtain ⟨⟨a, u⟩, hmem, hprod⟩ := x.property
    have ha : χ (scalarCenter a) = 1 := hmem.1
    have hu : π (D.unitaryLocalInclusion p u) v = v := hv ⟨u, hmem.2⟩
    rw [← hprod]
    change π (D.localScalarUnitaryProduct p (a, u)) v = v
    rw [D.localScalarUnitaryProduct_apply p, map_mul, Module.End.mul_apply, hu]
    change π (scalarCenter a : G) v = v
    rw [hact, ha]
    simp
  let : Module.Finite ℂ (fixedVectors π L.toSubgroup) := hAdm.2 L
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end Admissibility

omit [Module.Finite ℚ A] in
/-- A nonzero intertwiner out of the unitary restriction is injective on an irreducible
admissible subrepresentation of that restriction. -/
theorem similitudeRestrictionConstituent : D.SimilitudeRestrictionConstituentStatement := by
  classical
  let : Module.Finite ℚ A := D.finite_rat
  intro p V _ _ π Y _ _ σ hIrr hAdm ⟨f, hf⟩
  let j := D.unitaryLocalInclusion p
  let N := j.range
  let : N.Normal := by
    change (D.unitaryLocalInclusion p).range.Normal
    rw [D.unitaryLocalInclusion_range p]
    infer_instance
  let : (D.localScalarUnitaryProduct p).range.FiniteIndex :=
    (D.localScalarUnitaryProduct_range_open_normal_finiteIndex p).2.2
  let : (N ⊔ Subgroup.center _).FiniteIndex := by
    apply Subgroup.finiteIndex_of_le (H := (D.localScalarUnitaryProduct p).range)
    rintro _ ⟨⟨a, u⟩, rfl⟩
    rw [D.localScalarUnitaryProduct_apply p]
    exact mul_mem (Subgroup.mem_sup_right (D.localScalarSimilitude_mem_center p a))
      (Subgroup.mem_sup_left ⟨u, rfl⟩)
  obtain ⟨χ, ⟨_, hact⟩, _⟩ := admissibleSchur_centralCharacter π hAdm hIrr
  obtain ⟨_, m, W, hW, hspan⟩ :=
    FiniteIndexRestriction.finite_irreducible_restriction π N hIrr
      (fun z => ⟨(χ z : ℂ), hact z⟩)
  have hnonzero : ∃ (i : Fin m) (v : (W i).toSubmodule), f (v : V) ≠ 0 := by
    by_contra! h
    have hle : (⨆ i, (W i).toSubmodule) ≤ f.toLinearMap.ker :=
      iSup_le fun i v hv => LinearMap.mem_ker.mpr (h i ⟨v, hv⟩)
    rw [hspan] at hle
    apply hf
    ext v
    exact LinearMap.mem_ker.mp (hle (Submodule.mem_top : v ∈ ⊤))
  obtain ⟨i, v, hv⟩ := hnonzero
  let T : Subrepresentation (π.comp j) :=
    ⟨(W i).toSubmodule, fun u _ hv => (W i).apply_mem_toSubmodule (j.rangeRestrict u) hv⟩
  have hT : T.toRepresentation.IsIrreducible := by
    exact (Clifford.isIrreducible_comp_iff_of_surjective j.rangeRestrict
      j.rangeRestrict_surjective (W i).toRepresentation).mpr (hW i)
  let e : T.toRepresentation.IntertwiningMap (π.comp j) :=
    { toLinearMap := T.toSubmodule.subtype
      isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
  let g := f.comp e
  have hg : g ≠ 0 := by
    intro hg0
    exact hv (congrArg (fun h : T.toRepresentation.IntertwiningMap σ => h v) hg0)
  let : T.toRepresentation.IsIrreducible := hT
  have hgInjective := (Representation.IsIrreducible.injective_or_eq_zero g).resolve_right hg
  have hTAdm := isAdmissible_of_injective e Subtype.val_injective
    (D.isAdmissible_unitaryLocalRestriction p π hIrr hAdm)
  exact ⟨ModuleCat.of ℂ T.toSubmodule, T.toRepresentation, hT, hTAdm, ⟨g, hgInjective⟩,
    ⟨T, Representation.IntertwiningMap.id _, Function.surjective_id⟩⟩

end Langlands.Shimura.CentralSimpleUnitaryData
