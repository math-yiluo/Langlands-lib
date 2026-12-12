import Langlands.AlgebraicGeometry.FiniteEtale.FiniteSeparableFiberSplit
import Langlands.AlgebraicGeometry.FiniteEtale.PointPrecompositionAut
import Mathlib.FieldTheory.KrullTopology

/-!
# Galois action at a field-valued point
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PreGaloisCategory Topology

noncomputable section

namespace Langlands.AlgebraicGeometry.FiniteEtale

open PointTopology (ringTestMap)

universe u

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] {S : Scheme.{u}}
  (j : Spec (.of K) ⟶ S)

local notation "t" => Spec.algebraMap K Ω
local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)

variable (hs : ∀ Y : Cover S, Finite (Fiber (Spec.algebraMap K Ω ≫ j) Y))

private theorem galoisMap_comp_geometricPoint (σ : Gal(Ω/K)) :
    sp[σ.toRingHom] ≫ t = t := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : K →+* Ω => sp[f]) (RingHom.ext σ.commutes)

private def galoisPointLoop (σ : Gal(Ω/K)) : FundamentalGroup (t ≫ j) hs :=
  pointPrecompositionAut (g := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op)
    (by
      change sp[σ.toRingHom] ≫ t ≫ j = t ≫ j
      rw [← Category.assoc, galoisMap_comp_geometricPoint])

private theorem galoisPointLoop_smul_left (σ : Gal(Ω/K)) (Y : Cover S) (x : Fiber (t ≫ j) Y) :
    (galoisPointLoop j hs σ • x).left = sp[σ.toRingHom] ≫ x.left := rfl

/-- Field automorphisms act on finite étale fibres by precomposition at the
geometric point induced by a given field-valued point. -/
def fieldPointGaloisAction : Gal(Ω/K) →* FundamentalGroup (t ≫ j) hs where
  toFun := galoisPointLoop j hs
  map_one' := by
    apply fundamentalGroup_ext
    intro Y x
    apply Over.OverMorphism.ext
    rw [galoisPointLoop_smul_left, one_smul]
    change Spec.map (𝟙 (CommRingCat.of Ω)) ≫ x.left = x.left
    rw [Spec.map_id, Category.id_comp]
  map_mul' σ τ := by
    apply fundamentalGroup_ext
    intro Y x
    apply Over.OverMorphism.ext
    rw [mul_smul, galoisPointLoop_smul_left, galoisPointLoop_smul_left, galoisPointLoop_smul_left,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl

/-- The action agrees with the precomposition loop for the same field
automorphism. -/
theorem fieldPointGaloisAction_eq_pointPrecompositionAut
    (σ : Gal(Ω/K)) {a : Spec (.of Ω) ≅ Spec (.of Ω)}
    (ha : a.hom = sp[σ.toRingHom]) (hf : a.hom ≫ (t ≫ j) = t ≫ j) :
    fieldPointGaloisAction j hs σ = pointPrecompositionAut hf := by
  apply fundamentalGroup_ext
  intro Y x
  apply Over.OverMorphism.ext
  change (galoisPointLoop j hs σ • x).left =
    ((pointPrecompositionAut (hs := hs) hf).asIso.hom.app Y x).left
  rw [galoisPointLoop_smul_left, pointPrecompositionAut_app_left, ha]

/-- The field-point action is continuous for the Krull and evaluation
topologies. -/
theorem continuous_fieldPointGaloisAction [IsAlgClosed Ω] :
    Continuous (fieldPointGaloisAction j hs) := by
  rw [Topology.IsInducing.continuous_iff
    (PreGaloisCategory.autEmbedding_isClosedEmbedding _).isInducing, continuous_pi_iff]
  intro Y
  let ev := (evaluation (t ≫ j) hs Y).comp (fieldPointGaloisAction j hs)
  change Continuous ev
  apply continuous_of_continuousAt_one ev
  rw [ContinuousAt, nhds_discrete (Aut ((fiberFunctor (t ≫ j) hs).obj Y)),
    map_one, Filter.tendsto_pure]
  obtain ⟨E, hE, _, hsplit⟩ := finiteSeparableFiberSplit K Ω ((pullbackFunctor j).obj Y)
  refine (krullTopology_mem_nhds_one_iff K Ω _).mpr ⟨E, hE, ?_⟩
  intro σ hσ
  change ev σ = 1
  apply Aut.ext
  apply Iso.ext
  apply ConcreteCategory.hom_ext
  intro x
  change Fiber (t ≫ j) Y at x
  change (galoisPointLoop j hs σ • x) = x
  apply Over.OverMorphism.ext
  rw [galoisPointLoop_smul_left]
  obtain ⟨y, hy⟩ := hsplit (pullbackFiberEquiv j t (t ≫ j) rfl Y x)
  have hx := pullbackFiberEquiv_apply_left_fst j t (t ≫ j) rfl Y x
  rw [← hy] at hx
  let ySpec : Spec (.of E) ⟶ pullback Y.obj.hom j := y.left
  change (sp[E.val.toRingHom] ≫ ySpec) ≫ pullback.fst Y.obj.hom j = x.left at hx
  rw [Category.assoc] at hx
  have he : σ.toAlgHom.comp E.val = E.val :=
    AlgHom.ext (fun z => (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ z z.property)
  rw [← hx, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change sp[(σ.toAlgHom.comp E.val).toRingHom] ≫ ySpec ≫ _ = _
  rw [he]

end Langlands.AlgebraicGeometry.FiniteEtale
