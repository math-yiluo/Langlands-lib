import Langlands.Cohomology.SingularCochainSheaf.ContractibleStatement
import Langlands.Cohomology.ContractibleAcyclicity
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.Opposite

/-! # Singular cochains of a contractible space: proof -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace Langlands.Cohomology.SingularCochainSheaf

open IntervalProjection (point)

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The simplicial object in the opposite category of `R`-modules obtained from a simplicial
set by taking `M`-valued functions degreewise. -/
abbrev opSimplicial (A : SSet.{u}) : SimplicialObject (ModuleCat.{u} R)ᵒᵖ :=
  A ⋙ (functions R M).rightOp

/-- The alternating face complex of `opSimplicial`, a chain complex in the opposite category. -/
abbrev opComplex (Y : TopCat.{u}) : ChainComplex (ModuleCat.{u} R)ᵒᵖ ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (opSimplicial R M (TopCat.toSSet.obj Y))

lemma complex_d_eq (Y : TopCat.{u}) (n : ℕ) :
    (complex R M Y).d n (n + 1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD ((cosimplicial R M).obj (op Y)) n :=
  CochainComplex.of_d (fun n => ((cosimplicial R M).obj (op Y)).obj ⦋n⦌)
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD _) n

lemma opComplex_d_eq (Y : TopCat.{u}) (n : ℕ) :
    (opComplex R M Y).d (n + 1) n =
      AlgebraicTopology.AlternatingFaceMapComplex.objD
        (opSimplicial R M (TopCat.toSSet.obj Y)) n :=
  ChainComplex.of_d (fun n => (opSimplicial R M (TopCat.toSSet.obj Y)).obj (op ⦋n⦌))
    (AlgebraicTopology.AlternatingFaceMapComplex.objD _) n

/-- The singular cochain complex is the unopposite of `opComplex`. -/
def complexIsoUnop (Y : TopCat.{u}) :
    complex R M Y ≅ ((opComplex R M Y).unop : CochainComplex (ModuleCat.{u} R) ℕ) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i _ rfl
    simp only [Iso.refl_hom]
    change ((opComplex R M Y).d (i + 1) i).unop = _
    rw [opComplex_d_eq, complex_d_eq, AlgebraicTopology.AlternatingCofaceMapComplex.d_eq_unop_d]
    rfl)

/-- Homotopic maps of spaces induce homotopic maps of singular cochain complexes. -/
def homotopyMap {Y Y' : TopCat.{u}} {f g : Y ⟶ Y'} (H : TopCat.Homotopy f g) :
    Homotopy ((complexFunctor R M).map f.op) ((complexFunctor R M).map g.op) := by
  let H₁ := ((H.toSSet.toSimplicialObjectHomotopy).whiskerRight
    (functions R M).rightOp).toChainHomotopy
  let H₂ := H₁.unop
  refine (Homotopy.ofEq ?_).trans
    (((H₂.compLeft (complexIsoUnop R M Y').hom).compRight (complexIsoUnop R M Y).inv).trans
      (Homotopy.ofEq ?_))
  all_goals
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    simp [complexIsoUnop]
    rfl

lemma complex_d_apply (Y : TopCat.{u}) (n : ℕ) (φ : (TopCat.toSSet.obj Y).obj (op ⦋n⦌) → M)
    (σ : (TopCat.toSSet.obj Y).obj (op ⦋n + 1⦌)) :
    ((complex R M Y).d n (n + 1)).hom φ σ =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • φ ((TopCat.toSSet.obj Y).δ i σ) := by
  let ev : (((cosimplicial R M).obj (op Y)).obj ⦋n⦌ ⟶
      ((cosimplicial R M).obj (op Y)).obj ⦋n + 1⦌) →+ M :=
    { toFun := fun f => f.hom φ σ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := map_sum ev
    (fun i : Fin (n + 2) => ((-1 : ℤ) ^ (i : ℕ)) • ((cosimplicial R M).obj (op Y)).δ i)
    Finset.univ
  rw [complex_d_eq, AlgebraicTopology.AlternatingCofaceMapComplex.objD]
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_zsmul]
  rfl

instance (n : SimplexCategoryᵒᵖ) : Subsingleton ((TopCat.toSSet.obj point).obj n) :=
  ⟨fun _ _ => (TopCat.toSSetObjEquiv point n).injective
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

lemma point_eq (n : ℕ) (a b : (TopCat.toSSet.obj point).obj (op ⦋n⦌)) : a = b :=
  Subsingleton.elim a b

instance (n : SimplexCategoryᵒᵖ) : Nonempty ((TopCat.toSSet.obj point).obj n) :=
  ⟨(TopCat.toSSetObjEquiv point n).symm (ContinuousMap.const _ PUnit.unit)⟩

lemma point_d_apply (n : ℕ) (φ : (TopCat.toSSet.obj point).obj (op ⦋n⦌) → M)
    (σ : (TopCat.toSSet.obj point).obj (op ⦋n + 1⦌)) (τ : (TopCat.toSSet.obj point).obj (op ⦋n⦌)) :
    ((complex R M point).d n (n + 1)).hom φ σ = (if Even n then 0 else 1 : ℤ) • φ τ := by
  rw [complex_d_apply]
  simp_rw [Subsingleton.elim (_ : (TopCat.toSSet.obj point).obj (op ⦋n⦌)) τ]
  rw [← Finset.sum_smul, Fin.sum_neg_one_pow]
  simp [Nat.even_add]

lemma point_quasiIso : QuasiIso (spaceAugmentation R M point) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · constructor
      · rw [ShortComplex.moduleCat_exact_iff]
        intro x₂ _
        obtain ⟨τ⟩ : Nonempty ((TopCat.toSSet.obj point).obj (op ⦋0⦌)) := inferInstance
        refine ⟨x₂ τ, ?_⟩
        funext σ
        rw [point_eq 0 σ τ]
        rfl
      · rw [ModuleCat.mono_iff_injective]
        intro a b h
        obtain ⟨τ⟩ : Nonempty ((TopCat.toSSet.obj point).obj (op ⦋0⦌)) := inferInstance
        exact congrFun h τ
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)]
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    intro φ hφ
    obtain ⟨τ⟩ : Nonempty ((TopCat.toSSet.obj point).obj (op ⦋n + 1⦌)) := inferInstance
    obtain ⟨ρ⟩ : Nonempty ((TopCat.toSSet.obj point).obj (op ⦋n + 2⦌)) := inferInstance
    by_cases hn : Even n
    · refine ⟨0, ?_⟩
      have h := congrFun hφ ρ
      change ((complex R M point).d (n + 1) (n + 1 + 1)).hom φ ρ = 0 at h
      rw [point_d_apply R M (n + 1) φ ρ τ] at h
      have hn' : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp only [hn', ite_false, one_smul] at h
      rw [map_zero]
      funext σ
      rw [point_eq (n + 1) σ τ, h]
      rfl
    · obtain ⟨τ₀⟩ : Nonempty ((TopCat.toSSet.obj point).obj (op ⦋n⦌)) := inferInstance
      refine ⟨fun _ => φ τ, ?_⟩
      funext σ
      change ((complex R M point).d n (n + 1)).hom (fun _ => φ τ) σ = φ σ
      rw [point_d_apply R M n _ σ τ₀]
      simp only [hn, ite_false, one_smul]
      rw [point_eq (n + 1) σ τ]

end Langlands.Cohomology.SingularCochainSheaf

namespace Langlands.Cohomology

open SingularCochainSheaf
open IntervalProjection (point)

/-- On a contractible space the singular cochains with coefficients in `M` resolve `M`. -/
theorem contractibleSingularCochain : ContractibleSingularCochainStatement.{u} := by
  intro Y _ R _ M
  obtain ⟨y₀, ⟨H⟩⟩ := id_nullhomotopic Y
  let p : Y ⟶ point := IntervalProjection.toPoint Y
  let s : point ⟶ Y := IntervalProjection.fromPoint y₀
  have hsp : s ≫ p = 𝟙 point := by
    ext x
  let H' : TopCat.Homotopy (𝟙 Y) (p ≫ s) := H
  let e : HomotopyEquiv (complex R M point) (complex R M Y) :=
    { hom := (complexFunctor R M).map p.op
      inv := (complexFunctor R M).map s.op
      homotopyHomInvId := Homotopy.ofEq (by
        rw [← (complexFunctor R M).map_comp, ← op_comp, hsp, op_id, (complexFunctor R M).map_id])
      homotopyInvHomId := (Homotopy.ofEq (by rw [← (complexFunctor R M).map_comp, ← op_comp])).trans
        ((homotopyMap R M H').symm.trans
          (Homotopy.ofEq (by rw [op_id, (complexFunctor R M).map_id]))) }
  have h : spaceAugmentation R M Y = spaceAugmentation R M point ≫ e.hom := by
    refine HomologicalComplex.from_single_hom_ext ?_
    ext m
    rfl
  have h₁ := point_quasiIso R M
  have h₂ : QuasiIso e.hom := HomotopyEquiv.quasiIso_hom e
  rw [h]
  infer_instance

end Langlands.Cohomology
