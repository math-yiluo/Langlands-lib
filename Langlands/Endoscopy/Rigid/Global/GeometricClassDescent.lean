import Langlands.Endoscopy.Rigid.Global.GeometricClassCriterion

/-! # Descent of geometric idèle classes

A fixed class has a fixed representative. The principal multiplier of any
representative is recovered from one nonzero coefficient of the underlying
tensor. This gives descent to the idèle classes of a finite extension.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GeometricAdeles

open Galois NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global
open scoped TensorProduct NumberField

universe u

variable {F : Type u} [Field F] [NumberField F]

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F
local notation "Ā" => GeometricAdeles F

private theorem exists_projection (x : Āˣ) :
    ∃ l : Ā →ₗ[K] K, l x.val ≠ 0 ∧ ∀ g : Γ, ∀ a, l (act g a) = g (l a) := by
  classical
  let : Nontrivial Ā := (Algebra.TensorProduct.includeLeft_injective
    (R := F) (S := F) (A := K) (B := Adeles F)
    (AdeleRing.algebraMap_injective (𝓞 F) F)).nontrivial
  let b := Module.Free.chooseBasis F (Adeles F)
  let c := b.baseChange K
  have h : ∃ i, c.repr x.val i ≠ 0 := by
    by_contra! e
    apply x.ne_zero
    apply c.repr.injective
    rw [map_zero]
    exact Finsupp.ext e
  obtain ⟨i, hi⟩ := h
  refine ⟨c.coord i, hi, fun g a => ?_⟩
  change (b.baseChange K).repr (act g a) i = g ((b.baseChange K).repr a i)
  induction a using TensorProduct.inductionOn with
  | tmul r y =>
    rw [act_tmul, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul]
    simp [Algebra.smul_def]
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]

/-- One can choose a representative fixed by every automorphism fixing the class. -/
theorem exists_fixed_representative (c : ClassGroup F) :
    ∃ a, cl a = c ∧ ∀ g : Γ, actCl g c = c → actUnits g a = a := by
  obtain ⟨x, rfl⟩ := (show Function.Surjective (cl (F := F)) from
    QuotientGroup.mk'_surjective _) c
  obtain ⟨l, hl, he⟩ := exists_projection x
  let b := Units.mk0 (l x.val) hl
  refine ⟨x / principal b, ?_, fun g h => ?_⟩
  · rw [map_div, (cl_eq_one _).mpr ⟨b, rfl⟩, div_one]
  · rw [actCl_cl, ← div_eq_one, ← map_div cl (actUnits g x) x, cl_eq_one] at h
    obtain ⟨d, hd⟩ := h
    have hx := (eq_div_iff_mul_eq'.mp hd).symm
    have hb : g • b = d * b := by
      apply Units.ext
      change g (l x.val) = d.val * l x.val
      rw [← he, ← smul_eq_mul, ← map_smul]
      apply congrArg l
      rw [Algebra.smul_def]
      exact congrArg Units.val hx
    rw [map_div, hx, ← principal_smul, hb, map_mul, mul_div_mul_left_eq_div]

variable (E : IntermediateField F (AlgebraicClosure F)) [NumberField E]

theorem upIdele_principal (b : Eˣ) :
    upIdele E (IdeleGroup.unitEmbedding (𝓞 E) E b) =
      principal (Units.map E.val.toMonoidHom b) := by
  apply Units.ext
  change upTensor E ((numberFieldAdeleTensorEquiv F E).symm (algebraMap E (Adeles E) b.val)) = _
  rw [AlgEquiv.commutes]
  rfl

theorem upIdele_fixed (x : Ideles E) (g : Γ) (hg : g ∈ E.fixingSubgroup) :
    actUnits g (upIdele E x) = upIdele E x := by
  have e := upIdele_equivariant E g 1
    (fun a => ((E.mem_fixingSubgroup_iff g).mp hg a a.property).symm) x
  change upIdele E (ideleEquiv (RingEquiv.refl E) x) = _ at e
  rw [ideleEquiv_refl] at e
  exact e.symm

/-- Extension of scalars on idèle classes from a finite extension. -/
def upClass : IdeleClassGroup (𝓞 E) E →* ClassGroup F :=
  QuotientGroup.lift _ (cl.comp (upIdele E)) (by
    rintro _ ⟨b, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, upIdele_principal, cl_eq_one]
    exact ⟨_, rfl⟩)

theorem upClass_mk (x : Ideles E) : upClass E (QuotientGroup.mk x) = cl (upIdele E x) := rfl

theorem upClass_injective : Function.Injective (upClass E) := by
  apply (injective_iff_map_eq_one _).mpr
  intro c hc
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  rw [upClass_mk, cl_eq_one] at hc
  obtain ⟨b, hb⟩ := hc
  have : IsGalois E K := IsGalois.tower_top_of_isGalois F E _
  have eb : b.val ∈ Set.range (algebraMap E K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    let g := σ.restrictScalars F
    have eg : g ∈ E.fixingSubgroup := (E.fixingSubgroupEquiv.symm σ).property
    have h : g • b = b := principal_injective (by
      rw [principal_smul, hb, upIdele_fixed E x g eg])
    exact congrArg Units.val h
  obtain ⟨r, hr⟩ := eb
  have hr0 : r ≠ 0 := by
    intro h
    exact b.ne_zero (by rw [← hr, h, map_zero])
  let a := Units.mk0 r hr0
  have ha : Units.map E.val.toMonoidHom a = b := Units.ext hr
  rw [QuotientGroup.eq_one_iff]
  refine ⟨a, upIdele_injective E ?_⟩
  rw [upIdele_principal, ha, hb]

theorem exists_upClass (c : ClassGroup F)
    (h : ∀ g ∈ E.fixingSubgroup, actCl g c = c) : ∃ d, upClass E d = c := by
  obtain ⟨a, ha, he⟩ := exists_fixed_representative c
  obtain ⟨x, rfl⟩ := exists_upIdele E a (fun g hg => he g (h g hg))
  exact ⟨QuotientGroup.mk x, ha⟩

theorem upClass_equivariant [IsGalois F E] (g : Γ) (c : IdeleClassGroup (𝓞 E) E) :
    upClass E (relativeIdeleClassAut F E (g.restrictNormal E) c) = actCl g (upClass E c) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  exact congrArg cl (upIdele_equivariant E g (g.restrictNormal E)
    (fun y => AlgEquiv.restrictNormal_commutes g E y) x)

end Langlands.Endoscopy.Rigid.Global.GeometricAdeles
