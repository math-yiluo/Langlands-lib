import Langlands.Algebra.OrderedPBWSpanning
import Langlands.Algebra.SchurProof
import Langlands.Representation.RealReductive.CentralCharacterAdmissibilityStatement
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.IrreducibleGKFiniteGeneration
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Bilinear

/-! # Infinitesimal characters of irreducible Harish-Chandra modules -/

set_option autoImplicit false

noncomputable section

open Langlands.Archimedean (envelopingAction_intertwine)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.GKModule

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (X : GKModule.{u, v, w} R)

private theorem rank_le_aleph0_of_finitelyGenerated (hX : X.IsFinitelyGenerated) :
    Module.rank ℂ X.Space ≤ Cardinal.aleph0 := by
  let U := UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
  let b := Module.finBasis ℂ R.complexLieAlgebra
  let word := Langlands.Algebra.UniversalEnveloping.basisWord b
  have hU : Module.rank ℂ U ≤ Cardinal.aleph0 := by
    rw [← rank_top, ← Langlands.Algebra.UniversalEnveloping.span_basisWord_eq_top b]
    exact (rank_span_le (Set.range word)).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range word))
  let ρ := UniversalEnvelopingAlgebra.lift ℂ X.lieAction
  let : Module U X.Space := Module.compHom X.Space ρ.toRingHom
  let : IsScalarTower ℂ U X.Space := IsScalarTower.of_algebraMap_smul fun c x => by
    change ρ (algebraMap ℂ U c) x = c • x
    rw [AlgHom.commutes]
    rfl
  let : Module.Finite U X.Space := hX
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' U X.Space
  have hFinRank : Module.rank ℂ (Fin n → U) ≤ Cardinal.aleph0 := by
    rw [rank_pi]
    calc
      _ ≤ Cardinal.sum (fun _ : Fin n => (Cardinal.aleph0 : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ (fun _ => hU)
      _ ≤ Cardinal.aleph0 := by
        rw [Cardinal.sum_const, Cardinal.lift_aleph0]
        exact (Cardinal.mul_le_max_of_aleph0_le_right le_rfl).trans (max_le (by simp) le_rfl)
  have hMap := (f.restrictScalars ℂ).lift_rank_le_of_surjective hf
  have hPiLift : Cardinal.lift.{w} (Module.rank ℂ (Fin n → U)) ≤ Cardinal.aleph0 :=
    Cardinal.lift_le_aleph0.mpr hFinRank
  exact Cardinal.lift_le_aleph0.mp (hMap.trans hPiLift)

private theorem compactAction_commute_envelopingCenter (hR : R.IsInnerType)
    (z : R.envelopingCenter) (k : R.maximalCompact) :
    Commute (X.compactAction k) (UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val) := by
  let d := X.lieAction
  let A := R.complexAdjoint (k : G)
  let ρ := UniversalEnvelopingAlgebra.lift ℂ d
  have hLie (Z : R.complexLieAlgebra) (x : X.Space) :
      X.compactAction k (d Z x) = (d.comp A.toLieHom) Z (X.compactAction k x) :=
    X.compatible.2.2.2 k Z x
  have hAdjoint : UniversalEnvelopingAlgebra.lift ℂ (d.comp A.toLieHom) =
      ρ.comp (R.envelopingAdjoint (k : G)).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro Z
    change UniversalEnvelopingAlgebra.lift ℂ (d.comp A.toLieHom)
        (UniversalEnvelopingAlgebra.ι ℂ Z) =
      ρ (R.envelopingAdjoint (k : G) (UniversalEnvelopingAlgebra.ι ℂ Z))
    rw [R.envelopingAdjoint_ι]
    simp only [ρ, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]
    rfl
  apply LinearMap.ext
  intro x
  have h := envelopingAction_intertwine d (d.comp A.toLieHom) (X.compactAction k) hLie z.val x
  change X.compactAction k (ρ z.val x) =
    UniversalEnvelopingAlgebra.lift ℂ (d.comp A.toLieHom) z.val (X.compactAction k x) at h
  rw [hAdjoint, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    innerTypeEnvelopingCenter 𝔸 G R hR (k : G) z.val z.prop] at h
  exact h

/-- In inner type, an irreducible Harish-Chandra module has an infinitesimal character. -/
def IrreducibleGKInfinitesimalCharacterStatement : Prop :=
  R.IsInnerType → X.IsIrreducible →
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, HasSpecifiedInfinitesimalCharacter R X.lieAction χ

theorem irreducibleGKInfinitesimalCharacter : X.IrreducibleGKInfinitesimalCharacterStatement := by
  intro hR hX
  classical
  let : Nontrivial X.Space := hX.1
  let s : Set (Module.End ℂ X.Space) := Set.range X.compactAction ∪ Set.range X.lieAction
  let A := Algebra.adjoin ℂ s
  let action : Module A X.Space := Module.compHom X.Space A.val.toRingHom
  let tower : IsScalarTower ℂ A X.Space := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hSimple : IsSimpleModule A X.Space := (isSimpleModule_iff _ _).mpr {
    eq_bot_or_eq_top W := by
      let Wℂ := @Submodule.restrictScalars ℂ A X.Space _ _ _ _ action _ tower W
      have hK (k : R.maximalCompact) (x : X.Space) (hx : x ∈ Wℂ) : X.compactAction k x ∈ Wℂ := by
        let T : A := ⟨X.compactAction k, Algebra.subset_adjoin (Set.mem_union_left _ ⟨k, rfl⟩)⟩
        change T • x ∈ W
        exact W.smul_mem T hx
      have hLie (Z : R.complexLieAlgebra) (x : X.Space) (hx : x ∈ Wℂ) : X.lieAction Z x ∈ Wℂ := by
        let T : A := ⟨X.lieAction Z, Algebra.subset_adjoin (Set.mem_union_right _ ⟨Z, rfl⟩)⟩
        change T • x ∈ W
        exact W.smul_mem T hx
      rcases hX.2 Wℂ hK hLie with h | h
      · exact Or.inl ((@Submodule.restrictScalars_eq_bot_iff ℂ A X.Space _ _ _ _ action _ tower W).mp h)
      · exact Or.inr ((@Submodule.restrictScalars_eq_top_iff ℂ A X.Space _ _ _ _ action _ tower W).mp h) }
  have hRank := X.rank_le_aleph0_of_finitelyGenerated (X.isFinitelyGenerated_of_isIrreducible hX)
  have hSchur :=
    @Langlands.Renard.schurScalarOfModuleRankCountable A _ _ X.Space _ action _ tower hSimple hRank
  let ρ := UniversalEnvelopingAlgebra.lift ℂ X.lieAction
  let f := ρ.comp R.envelopingCenter.val
  let scalar : ℂ →ₐ[ℂ] Module.End ℂ X.Space := Algebra.ofId ℂ _
  have hScalar (z : R.envelopingCenter) : f z ∈ scalar.range := by
    have hCentral : A ≤ Subalgebra.centralizer ℂ {f z} := by
      apply Algebra.adjoin_le
      intro T hT
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro b hb
      rw [Set.mem_singleton_iff.mp hb]
      rcases hT with ⟨k, rfl⟩ | ⟨Z, rfl⟩
      · exact (X.compactAction_commute_envelopingCenter hR z k).eq.symm
      · have h := Subalgebra.mem_center_iff.mp z.prop (UniversalEnvelopingAlgebra.ι ℂ Z)
        have h' := congrArg ρ h
        rw [map_mul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] at h'
        exact h'.symm
    let c : Module.End A X.Space :=
      { toFun := f z
        map_add' := (f z).map_add
        map_smul' := fun T x =>
          LinearMap.congr_fun
            (((Subalgebra.mem_centralizer_iff ℂ).mp (hCentral T.prop)) (f z) rfl) x }
    obtain ⟨a, ha⟩ := hSchur.2 c
    exact ⟨a, LinearMap.ext fun x => DFunLike.congr_fun ha x⟩
  let e := AlgEquiv.ofInjective scalar (FaithfulSMul.algebraMap_injective ℂ (Module.End ℂ X.Space))
  refine ⟨e.symm.toAlgHom.comp (f.codRestrict scalar.range hScalar), ?_⟩
  intro z
  exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict scalar.range hScalar z)).symm

theorem isAdmissible_of_isIrreducible_of_centralCharacterAdmissibility
    (hAdmissible : CentralCharacterAdmissibilityStatement.{u, v, w}) (hR : R.IsInnerType)
    (hX : X.IsIrreducible) : X.IsAdmissible := by
  obtain ⟨χ, hχ⟩ := X.irreducibleGKInfinitesimalCharacter hR hX
  exact hAdmissible 𝔸 G R X (X.isFinitelyGenerated_of_isIrreducible hX) χ hχ

end Langlands.RealReductive.GKModule
