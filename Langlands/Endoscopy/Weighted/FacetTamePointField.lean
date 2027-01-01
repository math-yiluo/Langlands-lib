import Langlands.Endoscopy.Weighted.FacetTameSplitFieldProof
import Langlands.Endoscopy.Weighted.RootCoordinateDescent
import Langlands.Endoscopy.Weighted.LeviCoverIndexProof

/-! # A finite tame field for a chart and a geometric translating point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Henniart.Laumon
open Langlands.Geometry.Building (IsRamificationIndex IsValuationExtension)
open Langlands.GroupScheme.GaloisPointComparison
open scoped GeometricLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {M : Chart S P}
  {t : Transport S k}

local notation "Ω" => SeparableClosure F

/-- The stabilizer of a tame point contains the fixing subgroup of a finite
Kummer stage. -/
theorem exists_kummerField_fixes_point (M : Chart S P) (g : GeometricLie.Points Ω M.G)
    (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) :
    ∃ n : TameIndex (ringChar k), ∀ σ ∈ (B.kummerField n).fixingSubgroup, σ • g = g := by
  let H := MulAction.stabilizer Gal(Ω/F) g
  obtain ⟨E, hE, hfix⟩ := LeviCoverIndexProof.exists_finite_fixing M.G
    (fun _ : PUnit.{u + 1} => g)
  have hle : E.fixingSubgroup ≤ H := fun σ hσ =>
    MulAction.mem_stabilizer_iff.mpr (hfix σ hσ PUnit.unit)
  have ho : IsOpen (H : Set Gal(Ω/F)) :=
    Subgroup.isOpen_mono hle E.fixingSubgroup_isOpen
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  have : Nonempty (TameIndex (ringChar k)) := ⟨TameIndex.one hp⟩
  obtain ⟨n, hn⟩ := ho.isClosed_compl.isCompact.elim_directed_family_closed
    (fun n : TameIndex (ringChar k) => ((B.kummerField n).fixingSubgroup : Set Gal(Ω/F)))
    (fun n => IntermediateField.fixingSubgroup_isClosed (B.kummerField n))
    (by
      refine Set.disjoint_left.mpr fun σ hσ h => hσ (MulAction.mem_stabilizer_iff.mpr (hg σ ?_))
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
        B.fixes_tameField (Set.mem_iInter.mp h) ⟨x, hx⟩)
    (fun a b => ⟨TameIndex.mul hp a b,
      IntermediateField.fixingSubgroup_le (B.kummerField_mono (dvd_mul_right a.val b.val)),
      IntermediateField.fixingSubgroup_le (B.kummerField_mono (dvd_mul_left b.val a.val))⟩)
  refine ⟨n, fun σ hσ => MulAction.mem_stabilizer_iff.mp ?_⟩
  by_contra h
  exact Set.disjoint_left.mp hn h hσ

open private ringChar_residue_eq_frame from
  Langlands.Endoscopy.Weighted.FacetTameSplitFieldProof

/-- One finite tame Galois extension makes the chart rational and realizes a
tame geometric point by a rational section. -/
theorem exists_tamePointField (ht : M.Realizes t) (g : GeometricLie.Points Ω M.G)
    (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) :
    ∃ (l : Type u) (_ : Field l) (_ : ValuativeRel l) (_ : TopologicalSpace l)
      (_ : IsNonarchimedeanLocalField l) (_ : Algebra F l) (_ : FiniteDimensional F l)
      (_ : IsGalois F l) (e : ℕ) (j : l →ₐ[F] Ω),
      IsValuationExtension F l ∧ IsRamificationIndex F l e ∧ ¬ ringChar 𝓀[F] ∣ e ∧
      M.RationalOver j ∧ ∃ a : rationalPoints (baseChanged F l M.G),
        Lie.affineMap M.G j (Lie.affineBaseChangeEquiv F l M.G l
          (AffineWeil.sectionsCoeffEquiv l (baseChanged F l M.G) a)) = g := by
  obtain ⟨m, hm⟩ := M.exists_kummerField_rationalOver ht
  obtain ⟨n, hn⟩ := M.exists_kummerField_fixes_point g hg
  let q := TameIndex.mul (CharP.char_is_prime k (ringChar k)) m n
  let E := B.kummerField q
  have hm' : E.fixingSubgroup ≤ (B.kummerField m).fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (B.kummerField_mono (dvd_mul_right m.val n.val))
  have hn' : E.fixingSubgroup ≤ (B.kummerField n).fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (B.kummerField_mono (dvd_mul_left n.val m.val))
  obtain ⟨a, ha⟩ := GeometricLie.exists_towerPoint_of_fixed (E := E) (x := g)
    (fun σ hσ => hn σ (hn' hσ))
  let := LocalField.FiniteExtension.normedField F E
  let iV : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
  have iL : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField F E
  have : ValuativeExtension F E :=
    Langlands.GaloisCohomology.Local.spectral_valuativeExtension F E
  obtain ⟨e, he, heq⟩ := kummer_exists_ramificationIndex_dvd B q
  refine ⟨E, inferInstance, iV, inferInstance, iL, inferInstance, inferInstance, inferInstance,
    e, E.val, LocalField.FiniteExtension.algebraMap_vle_iff F E, he, ?_, ?_, a, ha⟩
  · rw [ringChar_residue_eq_frame A]
    exact fun h => q.prop.2 (h.trans heq)
  · have hfix (σ : Gal(Ω/F)) (hσ : ∀ z : E, σ (E.val z) = E.val z) :=
      hm σ (hm' ((IntermediateField.mem_fixingSubgroup_iff E σ).mpr fun z hz => hσ ⟨z, hz⟩))
    exact ⟨fun σ hσ => (hfix σ hσ).1, fun σ hσ => (hfix σ hσ).2⟩

end Langlands.Endoscopy.Weighted.Facet.Chart
