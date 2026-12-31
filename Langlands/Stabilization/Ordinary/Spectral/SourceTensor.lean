import Langlands.Stabilization.Ordinary.Spectral.SourceProducts

/-! # Source products in the transfer tensor space and at a discrete level -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.SourceProducts

open DiscreteInduction DiscreteCoverage
attribute [local instance] sourceSupportedGroup RationalTest.component_affine
  RationalTest.component_finiteType DiscreteCoverage.componentAffineHom

universe w r l
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {D : DiscreteSystem.{w} G}
  (M : D.Level)

/-- The one remaining factor is the joint archimedean block. -/
def blockEquiv : Option ↥M.finite ≃ ↥(blocks M.V) where
  toFun
    | none => ⟨none, none_mem_blocks _⟩
    | some v => ⟨some v.val, (some_mem_blocks M.V _).mpr ((M.finite_spec _).mp v.property)⟩
  invFun
    | ⟨none, _⟩ => none
    | ⟨some v, hv⟩ => some ⟨v, (M.finite_spec _).mpr ((some_mem_blocks M.V _).mp hv)⟩
  left_inv := by rintro (_ | v) <;> rfl
  right_inv := by rintro ⟨_ | v, _⟩ <;> rfl

variable {M} (A : SourceProducts.{r,l} ↥M.finite) {B : PlaceTests F}

/-- Local maps into the finite transfer tests. -/
structure TensorMaps (A : SourceProducts.{r,l} ↥M.finite) (B : PlaceTests F) where
  finite : ∀ v, (A.atPlace v).Test →ₗ[ℂ] B.Local (some v.val)

namespace TensorMaps

variable {A} (e : A.TensorMaps B)

def blockMap : ∀ b : ↥(blocks M.V), A.tests (B.Local none) ((blockEquiv M).symm b) →ₗ[ℂ] B.Local b.val
  | ⟨none, _⟩ => LinearMap.id (M := B.Local none)
  | ⟨some v, hv⟩ => e.finite ⟨v, (M.finite_spec _).mpr ((some_mem_blocks M.V _).mp hv)⟩

def tensor : MultilinearMap ℂ (A.tests (B.Local none)) (B.At M.V) :=
  (MultilinearMap.domDomCongrLinearEquiv' ℂ ℂ (A.tests (B.Local none)) (B.At M.V)
    (blockEquiv M)).symm ((PiTensorProduct.tprod ℂ).compLinearMap e.blockMap)

theorem tensor_apply (f : ∀ v, A.tests (B.Local none) v) :
    e.tensor f = PiTensorProduct.tprod ℂ (fun b => e.blockMap b (f ((blockEquiv M).symm b))) := rfl

/-- The factors at old places need to span the whole local space. At a
new place the only required vector is the prescribed unit. -/
def Covers (V : Finset (Place F)) : Prop :=
  ∀ v : M.finite, (Sum.inr v.val ∈ V → Function.Surjective (e.finite v)) ∧
    (Sum.inr v.val ∉ V → B.unit (some v.val) ∈ LinearMap.range (e.finite v))

variable {e} {V : Finset (Place F)}

theorem Covers.pure (h : e.Covers V) (hV : V ⊆ M.V)
    (x : ∀ b : ↥(blocks V), B.Local b.val) :
    transition (K := ℂ) B.unit (blocks_mono hV) (PiTensorProduct.tprod ℂ x) ∈ Set.range e.tensor := by
  rw [transition_tprod]
  have hm (b : ↥(blocks M.V)) : extend B.unit x b ∈ LinearMap.range (e.blockMap b) := by
    rcases b with ⟨_ | v, hv⟩
    · exact ⟨_, rfl⟩
    · let i : M.finite := ⟨v, (M.finite_spec _).mpr ((some_mem_blocks M.V _).mp hv)⟩
      by_cases hi : Sum.inr v ∈ V
      · exact (h i).1 hi _
      · have hx : some v ∉ blocks V := fun hv => hi ((some_mem_blocks V v).mp hv)
        rw [extend, dite_eq_right hx]
        exact (h i).2 hi
  choose y hy using hm
  obtain ⟨f, hf⟩ := ((blockEquiv M).piCongrLeft' (A.tests (B.Local none))).surjective y
  refine ⟨f, ?_⟩
  rw [tensor_apply]
  congr 1
  funext b
  exact (congrArg (e.blockMap b) (congrFun hf b)).trans (hy b)

theorem Covers.transition_mem (h : e.Covers V) (hV : V ⊆ M.V) (x : B.At V) :
    transition B.unit (blocks_mono hV) x ∈ Submodule.span ℂ (Set.range e.tensor) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (h.pure hV x))
  | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

variable {C : Coordinates B G} (e) (h : C.Fits M M.V)

/-- Multilinear product in the projected test space at the new level. -/
def product : MultilinearMap ℂ (A.tests (B.Local none)) M.Tests :=
  h.atLevel.compMultilinearMap e.tensor

variable {e h} {L : D.Level}

theorem Covers.enlarge_mem (hc : e.Covers V) (hV : V ⊆ M.V) (r : Refines L M)
    {x : B.At V} {f : L.Tests}
    (hx : h.adelic (transition B.unit (blocks_mono hV) x) = AdelicDiscrete.extend L f) :
    r.enlarge f ∈ Submodule.span ℂ (Set.range (e.product h)) := by
  have he : h.atLevel (transition B.unit (blocks_mono hV) x) = r.enlarge f := by
    funext i
    apply (M.test i).adelic_injective
    exact (congrFun hx i).trans (r.adelic_enlarge f i).symm
  rw [← he]
  have hs : Submodule.span ℂ (Set.range e.tensor) ≤
      (Submodule.span ℂ (Set.range (e.product h))).comap h.atLevel := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨g, rfl⟩
  exact hs (hc.transition_mem hV x)

end TensorMaps
end Langlands.Stabilization.Ordinary.Spectral.SourceProducts
