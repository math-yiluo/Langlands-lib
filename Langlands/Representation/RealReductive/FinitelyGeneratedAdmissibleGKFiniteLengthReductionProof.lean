import Langlands.Algebra.EnvelopingNoetherian
import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite
import Langlands.Representation.Archimedean.GKModuleQuotient
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionStatement

/-! # Finite length of finitely generated admissible modules from the Jacquet module -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean
open Langlands.Automorphic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule

/-- A linear map commuting with the Lie actions maps `𝔫^k X` into `𝔫^k Y`. -/
theorem map_nilradicalPower_le (P : ParabolicPair R) {X : GKModule.{u, v, w} R}
    {Y : GKModule.{u, v, w'} R} (f : X.Space →ₗ[ℂ] Y.Space)
    (hf : ∀ (Z : R.complexLieAlgebra) (x : X.Space), f (X.lieAction Z x) = Y.lieAction Z (f x)) :
    ∀ k : ℕ, (nilradicalPower P X k).map f ≤ nilradicalPower P Y k
  | 0 => le_top
  | k + 1 => by
    rw [nilradicalPower_succ, nilradicalPower_succ, Submodule.map_span_le]
    rintro _ ⟨Z, hZ, y, hy, rfl⟩
    refine Submodule.subset_span ⟨Z, hZ, f y, ?_, hf Z y⟩
    exact map_nilradicalPower_le P f hf k (Submodule.mem_map_of_mem hy)

/-- The `(𝔤_ℂ, K)`-module structure on a jointly stable subspace. -/
noncomputable def ofStable (X : GKModule.{u, v, w} R)
    (W : GKStableSubspaces X.compactAction X.lieAction) : GKModule.{u, v, w} R where
  Space := W.val
  compactAction := PlaceComponent.restrictCompact (W := W.val) W.prop
  lieAction := PlaceComponent.restrictLie (W := W.val) W.prop
  compatible := by
    have hW : PlaceComponent.IsStable X.compactAction X.lieAction W.val := W.prop
    have hgk := X.compatible
    let incl := W.val.subtype.intertwiningMap_of_isIntertwiningMap
      (PlaceComponent.restrictCompact hW) X.compactAction fun _ _ => rfl
    refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ Y hγ x ℓ => ?_, fun k Y x => ?_⟩
    · exact (FiniteVectors.isFiniteVector_map_iff incl Subtype.val_injective x).mp (hgk.1 x)
    · obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
      rw [← hℓ']
      exact hgk.2.1 x ℓ'
    · obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
      rw [← hℓ']
      exact hgk.2.2.1 γ Y hγ x ℓ'
    · exact Subtype.ext (hgk.2.2.2 k Y x)

/-- The `(𝔤_ℂ, K)`-module structure on the quotient by a jointly stable subspace. -/
noncomputable def quotientOf (X : GKModule.{u, v, w} R) (S : Submodule ℂ X.Space)
    (hS : IsGKSubmodule X.compactAction X.lieAction S) : GKModule.{u, v, w} R where
  Space := X.Space ⧸ S
  compactAction := X.compactAction.quotient S fun k _ hx => hS.1 k _ hx
  lieAction := quotientLieAction X.lieAction S fun Z _ hx => hS.2 Z _ hx
  compatible := isGKModule_quotient R.harishChandraPair X.compatible S _ _

/-- Finite generation over `U(𝔤_ℂ)` passes to the target of a surjective map commuting with the
Lie actions. -/
theorem isFinitelyGenerated_of_surjective {X Y : GKModule.{u, v, w} R}
    (f : X.Space →ₗ[ℂ] Y.Space)
    (hf : ∀ (Z : R.complexLieAlgebra) (x : X.Space), f (X.lieAction Z x) = Y.lieAction Z (f x))
    (hs : Function.Surjective f) (hX : X.IsFinitelyGenerated) : Y.IsFinitelyGenerated := by
  let _ : Module (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space :=
    Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
  let _ : Module (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) Y.Space :=
    Module.compHom Y.Space (UniversalEnvelopingAlgebra.lift ℂ Y.lieAction).toRingHom
  have hX' : Module.Finite (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space := hX
  let g : X.Space →ₗ[UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra] Y.Space :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun u x => envelopingAction_intertwine X.lieAction Y.lieAction f hf u x }
  exact Module.Finite.of_surjective g hs

/-- Finite generation over `U(𝔤_ℂ)` passes to the source of an injective map commuting with the
Lie actions, since `U(𝔤_ℂ)` is Noetherian. -/
theorem isFinitelyGenerated_of_injective {X Y : GKModule.{u, v, w} R}
    (f : X.Space →ₗ[ℂ] Y.Space)
    (hf : ∀ (Z : R.complexLieAlgebra) (x : X.Space), f (X.lieAction Z x) = Y.lieAction Z (f x))
    (hi : Function.Injective f) (hY : Y.IsFinitelyGenerated) : X.IsFinitelyGenerated := by
  have : IsNoetherianRing (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :=
    Langlands.Algebra.UniversalEnveloping.envelopingNoetherian ℂ R.complexLieAlgebra
  let _ : Module (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space :=
    Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
  let _ : Module (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) Y.Space :=
    Module.compHom Y.Space (UniversalEnvelopingAlgebra.lift ℂ Y.lieAction).toRingHom
  have hY' : Module.Finite (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) Y.Space := hY
  let g : X.Space →ₗ[UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra] Y.Space :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun u x => envelopingAction_intertwine X.lieAction Y.lieAction f hf u x }
  show Module.Finite (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space
  exact Module.Finite.of_injective g hi

/-- The annihilator of a stable subspace, intersected with a stable subspace of the dual, is
stable under the transposed Lie action. -/
theorem isLieStableDual_inf_dualAnnihilator (X : GKModule.{u, v, w} R)
    {J : Submodule ℂ (Module.Dual ℂ X.Space)} (hJ : X.IsLieStableDual J)
    (W : GKStableSubspaces X.compactAction X.lieAction) :
    X.IsLieStableDual (J ⊓ W.val.dualAnnihilator) := by
  intro Z l hl
  obtain ⟨hlJ, hlW⟩ := Submodule.mem_inf.mp hl
  refine Submodule.mem_inf.mpr ⟨hJ Z l hlJ, (Submodule.mem_dualAnnihilator _).mpr fun x hx => ?_⟩
  exact (Submodule.mem_dualAnnihilator _).mp hlW _ (W.prop.2 Z x hx)

end GKModule

set_option maxHeartbeats 400000 in
/-- Wallach's reduction of Theorem 4.2.1 to the Jacquet module: `W ↦ X^*[𝔫] ∩ W^⊥` is a
strictly antitone map from the stable subspaces of `X` to the `𝔤_ℂ`-stable subspaces of
`X^*[𝔫]`. -/
theorem finitelyGeneratedAdmissibleGKFiniteLengthReduction :
    FinitelyGeneratedAdmissibleGKFiniteLengthReductionStatement.{u, v, w} := by
  classical
  intro hmin hcass hosb hexact hjac 𝔸 _ _ _ _ _ G _ _ _ R hinner X hadm hfg
  obtain ⟨P, hP⟩ := hmin 𝔸 G R
  obtain ⟨hJ, hLT, hGT⟩ := hjac 𝔸 G R hinner P hP X hadm hfg
  let Φ : GKStableSubspaces X.compactAction X.lieAction → X.JacquetSubmodules P := fun W =>
    ⟨X.jacquetModule P ⊓ W.val.dualAnnihilator, inf_le_left,
      GKModule.isLieStableDual_inf_dualAnnihilator X hJ W⟩
  have hΦ : StrictAnti Φ := by
    intro W W' hlt
    have hle : W.val ≤ W'.val := hlt.le
    refine lt_of_le_not_ge (inf_le_inf_left _ (Submodule.dualAnnihilator_anti hle)) ?_
    intro hge
    obtain ⟨x₀, hx₀W', hx₀W⟩ := IsConcreteLE.exists_of_lt (show W.val < W'.val from hlt)
    let V := X.ofStable W'
    let WN : Submodule ℂ V.Space := W.val.comap W'.val.subtype
    have hWN : IsGKSubmodule V.compactAction V.lieAction WN :=
      ⟨fun k x hx => W.prop.1 k x.1 hx, fun Z x hx => W.prop.2 Z x.1 hx⟩
    let Q := V.quotientOf WN hWN
    have hadmV : V.IsAdmissible :=
      hadm.of_injective (W'.val.subtype.intertwiningMap_of_isIntertwiningMap
        V.compactAction X.compactAction fun _ _ => rfl) Subtype.val_injective
    have hfgV : V.IsFinitelyGenerated :=
      GKModule.isFinitelyGenerated_of_injective (Y := X) W'.val.subtype (fun _ _ => rfl)
        Subtype.val_injective hfg
    have hadmQ : Q.IsAdmissible :=
      hadmV.of_surjective V.compatible.1 V.compatible.2.1
        (WN.mkQ.intertwiningMap_of_isIntertwiningMap V.compactAction Q.compactAction
          fun _ _ => rfl) WN.mkQ_surjective
    have hfgQ : Q.IsFinitelyGenerated :=
      GKModule.isFinitelyGenerated_of_surjective (X := V) (Y := Q) WN.mkQ (fun _ _ => rfl)
        WN.mkQ_surjective hfgV
    have hQ : Nontrivial Q.Space := by
      refine ⟨⟨WN.mkQ ⟨x₀, hx₀W'⟩, 0, fun h => hx₀W ?_⟩⟩
      exact (Submodule.Quotient.mk_eq_zero WN).mp h
    obtain ⟨-, hne⟩ := hcass 𝔸 G R hinner P hP Q hadmQ hfgQ hQ
    obtain ⟨lbar, hlbar0, hlbar⟩ :=
      Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let l : Module.Dual ℂ V.Space := lbar ∘ₗ WN.mkQ
    have hl : l ∈ V.jacquetModule P := by
      refine Submodule.mem_iSup_of_mem 1 ?_
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      exact hlbar (GKModule.map_nilradicalPower_le P (X := V) (Y := Q) WN.mkQ
        (fun _ _ => rfl) 1 (Submodule.mem_map_of_mem hx))
    obtain ⟨μ, hμ, hμl⟩ := hexact 𝔸 G R P V X (hosb 𝔸 G R hinner P hP X hadm hfg) W'.val.subtype
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ Subtype.val_injective l hl
    have hμW : μ ∈ (Φ W).val := by
      refine Submodule.mem_inf.mpr ⟨hμ, (Submodule.mem_dualAnnihilator _).mpr fun x hx => ?_⟩
      have h1 : μ x = l ⟨x, hle hx⟩ := by
        rw [← hμl]
        rfl
      rw [h1]
      exact (congrArg lbar
        ((Submodule.Quotient.mk_eq_zero WN (x := ⟨x, hle hx⟩)).mpr hx)).trans (map_zero lbar)
    have hμW' : μ ∈ W'.val.dualAnnihilator := (Submodule.mem_inf.mp (hge hμW)).2
    have hl0 : ∀ y : V.Space, l y = 0 := fun y => by
      rw [← hμl]
      exact (Submodule.mem_dualAnnihilator _).mp hμW' _ y.2
    apply hlbar0
    refine LinearMap.ext fun q => ?_
    obtain ⟨y, rfl⟩ := WN.mkQ_surjective q
    exact hl0 y
  exact ⟨hΦ.wellFoundedLT, hΦ.wellFoundedGT⟩

end Langlands.RealReductive
