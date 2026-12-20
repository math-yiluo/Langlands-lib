import Langlands.Endoscopy.Real.ProductCMPair
import Langlands.Endoscopy.Real.ProductCharacterInduction
import Langlands.ClassFieldTheory.Local.NormExistenceFiniteSupport

/-! # The finite diagonal class and induction from the local norm subgroup -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM.AuxiliaryField

open Parameter Global Global.AdelicFunctoriality Global.CompletionPadic Global.CMHalfWeight
open scoped Global.AdelicFunctoriality.FiniteExtension

universe u
variable {K : Type u} [Field K] [NumberField K] (L : AuxiliaryField K)
  (v : FinitePlace K) (e : RecAt v)

theorem determinant_index (h : ¬ L.Split v) :
    (L.determinant.finiteComponent v).toMonoidHom.ker.index = 2 := by
  let q := placeAbove L.E v
  let := L.unique_of_not_split v h
  have hd : Module.finrank (FiniteCompletion K v) (FiniteCompletion L.E q.1) = 2 :=
    (localDegree_eq_global_of_unique q (fun _ => Subsingleton.elim _ _)).trans
      (Algebra.IsQuadraticExtension.finrank_eq_two K L.E)
  let := show Algebra.IsQuadraticExtension (FiniteCompletion K v) (FiniteCompletion L.E q.1) from
    ⟨hd⟩
  let : IsAbelianGalois (FiniteCompletion K v) (FiniteCompletion L.E q.1) := {
    is_comm := ⟨fun x y => (IsCyclic.commGroup (α :=
      FiniteCompletion L.E q.1 ≃ₐ[FiniteCompletion K v] FiniteCompletion L.E q.1)).mul_comm x y⟩ }
  rw [L.determinant_local_kernel v q]
  exact (ClassFieldTheory.Local.normSubgroup_index_eq_finrank (padicField v)
    (FiniteCompletion L.E q.1)).trans hd

theorem determinant_trivial_iff : L.determinant.finiteComponent v = 1 ↔ L.Split v := by
  refine ⟨fun ht => ?_, L.determinant_of_split v⟩
  by_contra hn
  have hi := L.determinant_index v hn
  have he : (L.determinant.finiteComponent v).toMonoidHom.ker = ⊤ := by
    rw [ht]
    exact top_unique fun _ _ => rfl
  rw [he] at hi
  simp at hi

/-- Inverse image of the local norm group under the abelian coordinate. -/
def normWeil : Subgroup (WeilAt v) :=
  (L.determinant.finiteComponent v).toMonoidHom.ker.comap (artinHom v e).toMonoidHom

theorem mem_normWeil (q : FinitePlacesAbove L.E v) (w : WeilAt v) :
    w ∈ L.normWeil v e ↔ ∃ y, FiniteExtension.localUnitNorm v q.1 y = artin v e w := by
  unfold normWeil
  rw [L.determinant_local_kernel v q]
  rfl

theorem normWeil_open : IsOpen (L.normWeil v e : Set (WeilAt v)) := by
  let f := (L.determinant.finiteComponent v).comp (artinHom v e)
  have he : (L.normWeil v e : Set (WeilAt v)) = f ⁻¹' ({-1} : Set ℂˣ)ᶜ := by
    ext w
    change f w = 1 ↔ f w ≠ -1
    have hs : f w ^ 2 = 1 := by
      change L.determinant (finiteClassInclusion K v (artin v e w)) ^ 2 = 1
      rw [← ContinuousMonoidHom.pow_apply, L.determinant_sq]
      rfl
    rw [← Units.val_inj, Ne, ← Units.val_inj]
    have hx : (f w : ℂ) ^ 2 = 1 := congrArg Units.val hs
    rcases sq_eq_one_iff.mp hx with hw | hw <;> norm_num [hw]
  rw [he]
  exact isClosed_singleton.isOpen_compl.preimage f.continuous

theorem normWeil_index (h : ¬ L.Split v) : (L.normWeil v e).index = 2 := by
  unfold normWeil
  exact ((L.determinant.finiteComponent v).toMonoidHom.ker.index_comap_of_surjective
    (f := (artinHom v e).toMonoidHom) (artin_surjective v e)).trans (L.determinant_index v h)

instance : (L.normWeil v e).FiniteIndex := by
  constructor
  by_cases h : L.Split v
  · have he : L.normWeil v e = ⊤ := by
      apply top_unique
      intro w _
      change L.determinant.finiteComponent v (artin v e w) = 1
      rw [L.determinant_of_split v h]
      rfl
    simp [he]
  · simp [L.normWeil_index v e h]

namespace LocalPair

variable {L v} {χ : HeckeCharacter L.E} (P : L.LocalPair v χ)

theorem injective (h : ¬ L.Split v) : Function.Injective P.coord := by
  have hn : P.coord 0 ≠ P.coord 1 := by
    intro he
    apply h
    apply (L.determinant_trivial_iff v).mp
    apply ContinuousMonoidHom.ext
    intro x
    have ht := DFunLike.congr_fun (he.trans (P.twist h)) x
    change P.coord 0 x = P.coord 0 x * L.determinant.finiteComponent v x at ht
    exact mul_left_cancel (ht.symm.trans (mul_one _).symm)
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hn he).elim
  · exact (hn he.symm).elim
  · rfl

theorem on_norm (h : ¬ L.Split v) (q : FinitePlacesAbove L.E v) (j : Fin 2)
    (y : (FiniteCompletion L.E q.1)ˣ) :
    P.coord j (FiniteExtension.localUnitNorm v q.1 y) = χ.finiteComponent q.1 y :=
  (P.nonsplit h q _).mpr ⟨j, rfl⟩ y

/-- The common restriction on the subgroup above the norm image at a nonsplit place. -/
def restriction : L.normWeil v e →* ℂˣ :=
  ((P.coord 0).comp (artinHom v e)).toMonoidHom.comp (L.normWeil v e).subtype

theorem restriction_continuous : Continuous (P.restriction e) :=
  ((P.coord 0).comp (artinHom v e)).continuous.comp continuous_subtype_val

theorem restriction_apply (h : ¬ L.Split v) (q : FinitePlacesAbove L.E v)
    (w : L.normWeil v e) (y : (FiniteCompletion L.E q.1)ˣ)
    (hy : FiniteExtension.localUnitNorm v q.1 y = artin v e w.val) :
    P.restriction e w = χ.finiteComponent q.1 y := by
  change P.coord 0 (artin v e w.val) = _
  rw [← hy, P.on_norm h]

theorem induction (h : ¬ L.Split v) :
    ∃ T : (Fin 2 → ℂ) ≃ₗ[ℂ] FiniteRepresentation.induce (L.normWeil v e)
        (FiniteRepresentation.of (characterRepresentation (P.restriction e))),
      ∀ (w : WeilAt v) (d : SL₂) (x : Fin 2 → ℂ),
        T (((diagonalRep e P.coord).val (w, d)).val *ᵥ x) =
          (FiniteRepresentation.induce (L.normWeil v e)
            (FiniteRepresentation.of (characterRepresentation (P.restriction e)))).representation
              w (T x) := by
  apply diagonalRep_induction e P.coord _ _ (P.injective h) (L.normWeil_index v e h)
  intro i w
  let q := placeAbove L.E v
  obtain ⟨y, hy⟩ := (L.mem_normWeil v e q w).mp w.property
  rw [P.restriction_apply e h q w y hy, ← hy, P.on_norm h]

/-- Split places permit repeated characters, so use the enumeration of the
places above `v` there. At nonsplit places the norm fibre has no repetitions. -/
theorem reindex (Q : L.LocalPair v χ) :
    ∃ σ : Equiv.Perm (Fin 2), P.coord = Q.coord ∘ σ := by
  by_cases h : L.Split v
  · obtain ⟨a, ha⟩ := P.split h
    obtain ⟨b, hb⟩ := Q.split h
    refine ⟨a.trans b.symm, ?_⟩
    funext i
    rw [Function.comp_apply, ha, hb]
    exact congrArg (fun q : FinitePlacesAbove L.E v =>
      (χ.finiteComponent q.1).comp (completionUnitInclusion v q.1))
      (b.apply_symm_apply (a i)).symm
  · let q := placeAbove L.E v
    choose f hf using fun i => (Q.nonsplit h q (P.coord i)).mp (P.on_norm h q i)
    have hi : Function.Injective f := by
      intro i j hij
      apply P.injective h
      rw [hf i, hf j, hij]
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), funext hf⟩

def parameter : LClass .nonarchimedean (WeilAt v) 2 :=
  lClassOf (diagonalRep e P.coord)

theorem parameter_eq (Q : L.LocalPair v χ) : P.parameter e = Q.parameter e := by
  obtain ⟨σ, hσ⟩ := P.reindex Q
  unfold parameter
  rw [hσ, diagonalRep_perm]

theorem parameter_split (h : L.Split v) (a : Fin 2 ≃ FinitePlacesAbove L.E v) :
    P.parameter e = lClassOf (diagonalRep e fun i =>
      (χ.finiteComponent (a i).1).comp (completionUnitInclusion v (a i).1)) := by
  obtain ⟨b, hb⟩ := P.split h
  let f (q : FinitePlacesAbove L.E v) :=
    (χ.finiteComponent q.1).comp (completionUnitInclusion v q.1)
  have he : P.coord = (f ∘ a) ∘ (b.trans a.symm) := by
    funext i
    exact (hb i).trans (congrArg f (a.apply_symm_apply (b i)).symm)
  unfold parameter
  rw [he, diagonalRep_perm]
  rfl

theorem determinant_apply (w : WeilAt v) (d : SL₂) :
    ((diagonalRep e P.coord).val (w, d)).val.det =
      (L.determinant.finiteComponent v (artin v e w) : ℂ) := by
  rw [diagonalRep_det, ← P.det]
  simp

end LocalPair
end Langlands.Endoscopy.Real.ProductGlobalization.CM.AuxiliaryField
