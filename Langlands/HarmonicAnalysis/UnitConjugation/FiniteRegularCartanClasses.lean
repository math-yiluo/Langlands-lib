import Langlands.Algebra.AlgebraHomFiniteConjugacy
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood
import Langlands.LocalField.FiniteReducedAlgebraTypes

/-! # Finite conjugacy classes of regular Cartans -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Set
open scoped TensorProduct

universe u v

section Cartans

variable (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A]

private def conjugationAlg (g : Aˣ) : A ≃ₐ[F] A :=
  MulSemiringAction.toAlgEquiv F A (ConjAct.toConjAct g)

private theorem conjugationAlg_apply (g : Aˣ) (x : A) :
    conjugationAlg F g x = (g : A) * x * ((g⁻¹ : Aˣ) : A) := rfl

private theorem conjugationAlg_one :
    (conjugationAlg F (1 : Aˣ)).toAlgHom = AlgHom.id F A := by
  ext x
  rw [AlgEquiv.coe_toAlgHom, conjugationAlg_apply]
  simp

private theorem conjugationAlg_mul (g h : Aˣ) :
    (conjugationAlg F g).toAlgHom.comp (conjugationAlg F h).toAlgHom =
      (conjugationAlg F (g * h)).toAlgHom := by
  ext x
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, conjugationAlg_apply, Units.val_mul,
    mul_inv_rev, mul_assoc]

private def conjugateAlgebras : Setoid (Subalgebra F A) where
  r C D := ∃ g : Aˣ, C.map (conjugationAlg F g).toAlgHom = D
  iseqv := by
    refine ⟨fun C => ⟨1, by rw [conjugationAlg_one, Subalgebra.map_id]⟩, ?_, ?_⟩
    · rintro C D ⟨g, hg⟩
      exact ⟨g⁻¹, by rw [← hg, Subalgebra.map_map, conjugationAlg_mul, inv_mul_cancel,
        conjugationAlg_one, Subalgebra.map_id]⟩
    · rintro C D E ⟨g, hg⟩ ⟨h, hh⟩
      exact ⟨h * g, by rw [← conjugationAlg_mul, ← Subalgebra.map_map, hg, hh]⟩

private theorem centralizer_map_conjugationAlg (g : Aˣ) (x : A) :
    (Subalgebra.centralizer F ({x} : Set A)).map (conjugationAlg F g).toAlgHom =
      Subalgebra.centralizer F ({conjugationAlg F g x} : Set A) := by
  let e := conjugationAlg F g
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change z ∈ Subalgebra.centralizer F ({x} : Set A) at hz
    rw [IdempotentCentralizer.mem_centralizer_singleton_iff F] at hz ⊢
    change e x * e z = e z * e x
    rw [← map_mul, ← map_mul, hz]
  · intro hy
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [IdempotentCentralizer.mem_centralizer_singleton_iff F] at hy
    refine ⟨z, (IdempotentCentralizer.mem_centralizer_singleton_iff F).mpr (e.injective ?_), rfl⟩
    rw [map_mul, map_mul]
    exact hy

variable [CharZero F] [FiniteDimensional F A] [IsSemisimpleRing A]

private theorem cartanClass_eq_iff {x y : A} (hx : x ∈ regularSet F A)
    (hy : y ∈ regularSet F A) :
    Quotient.mk (conjugateAlgebras (A := A) F) (Subalgebra.centralizer F ({y} : Set A)) =
      Quotient.mk _ (Subalgebra.centralizer F ({x} : Set A)) ↔
        ∃ g : Aˣ, Commute x ((g : A) * y * ((g⁻¹ : Aˣ) : A)) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    refine ⟨g, (IdempotentCentralizer.mem_centralizer_singleton_iff F).1 ?_⟩
    rw [← conjugationAlg_apply F g y, ← hg]
    exact ⟨y, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl, rfl⟩
  · rintro ⟨g, hg⟩
    apply Quotient.sound
    refine ⟨g, ?_⟩
    rw [centralizer_map_conjugationAlg F]
    have hz : conjugationAlg F g y ∈ regularSet F A :=
      (conj_mem_regularSet_iff F g y).2 hy
    exact (centralizer_eq_of_commuting_regular hx hz hg.eq).symm

end Cartans

/-- The regular Cartans of a semisimple local algebra have a finite family
of representatives with exactly one representative for each conjugacy class. -/
def FiniteRegularCartanClassesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
    ∃ S : Finset A, (∀ x ∈ S, x ∈ regularSet F A) ∧
      ∀ y ∈ regularSet F A, ∃! x, x ∈ S ∧
        ∃ g : Aˣ, Commute x ((g : A) * y * ((g⁻¹ : Aˣ) : A))

theorem finiteRegularCartanClasses : FiniteRegularCartanClassesStatement.{u, v} := by
  classical
  intro F _ _ _ _ _ A _ _ _ _
  let C (x : A) := Subalgebra.centralizer F ({x} : Set A)
  let q := Quotient.mk (conjugateAlgebras (A := A) F)
  let r (x : regularSet F A) := q (C x.val)
  obtain ⟨I, hI, B, _, _, hB, hModel⟩ :=
    LocalField.finiteReducedAlgebraTypes.{u, v} F (Module.finrank F A)
  let : Finite I := hI
  have (i : I) : FiniteDimensional F (B i) := (hB i).1
  have (i : I) : IsReduced (B i) := (hB i).2
  have (i : I) : IsSemisimpleRing (B i ⊗[F] A) :=
    Langlands.Algebra.isSemisimpleRing_tensor_of_finiteReduced F (B i) A
  choose maps hMaps using fun i =>
    Langlands.Algebra.algebraHomFiniteConjugacy.{u, u, v} F (B i) A
  let T := ⋃ i, (fun g : B i →ₐ[F] A => q g.range) '' (maps i : Set (B i →ₐ[F] A))
  have hT : T.Finite := Set.finite_iUnion fun i => (maps i).finite_toSet.image _
  have hCover : range r ⊆ T := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨_, _, hComm, hRed⟩ := regularCentralizerStructure F A x.val x.property
    let : CommRing (C x.val) := { (inferInstance : Ring (C x.val)) with mul_comm := hComm }
    let : IsReduced (C x.val) := hRed
    obtain ⟨i, ⟨e⟩⟩ := hModel (C x.val) (C x.val).toSubmodule.finrank_le
    let f := (C x.val).val.comp e.symm.toAlgHom
    have hf : f.range = C x.val := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact (e.symm w).property
      · intro hz
        refine ⟨e ⟨z, hz⟩, ?_⟩
        exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
    obtain ⟨g, hg, u, hu⟩ := hMaps i f
    have hMap : g.range.map (conjugationAlg F u).toAlgHom = C x.val := by
      rw [← hf, ← AlgHom.range_comp]
      congr 1
      ext z
      exact (hu z).symm
    exact mem_iUnion.mpr ⟨i, g, hg, Quotient.sound ⟨u, hMap⟩⟩
  let J := range r
  have : Finite J := (hT.subset hCover).to_subtype
  let : Fintype J := Fintype.ofFinite J
  let rep (j : J) : regularSet F A := j.property.choose
  have hRep (j : J) : r (rep j) = j.val := j.property.choose_spec
  let S := Finset.univ.image (fun j : J => (rep j).val)
  refine ⟨S, ?_, fun y hy => ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (rep j).property
  let j : J := ⟨r ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩⟩
  refine ⟨(rep j).val, ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
    (cartanClass_eq_iff F (rep j).property hy).1 (hRep j).symm⟩, ?_⟩
  rintro x ⟨hx, hConj⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  have hi := (cartanClass_eq_iff F (rep i).property hy).2 hConj
  have hij : i = j := Subtype.ext ((hRep i).symm.trans hi.symm)
  exact congrArg (fun i : J => (rep i).val) hij

end Langlands.HarmonicAnalysis.UnitConjugation
