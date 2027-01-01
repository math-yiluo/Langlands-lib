import Langlands.Endoscopy.TwistedAubert.CuspidalTop
import Langlands.Representation.Aubert.QuasicuspidalCutVanishing

/-! # The unique possible top cut for a uniform cuspidal support -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear SmoothRep Geometric CuspidalSupport Aubert Aubert.ActualCutComplex
universe u v

variable {n : ℕ}

/-- With equally many blocks, inclusion of the conjugated Levi already
induces a bijection on blocks. Uniformity then fixes the ordered shape. -/
private theorem uniform_shape_eq {F : Type u} [Field F] {B C : BlockShape n}
    (hB : ∀ i j, B.size i = B.size j) (hl : C.length = B.length)
    (w : Equiv.Perm (Fin n))
    (hw : (B.leviSubgroup F).map (MulAut.conj (permutation n F w)).toMonoidHom ≤
      C.leviSubgroup F) : C = B := by
  have hlabel (x : Fin n) : blockIndex C (w x) = blockMap B C w (blockIndex B x) :=
    JacquetBlockBound.blockIndex_eq_of_conjugatedLevi_le B C w hw
      (blockIndex_index B (blockIndex B x) ⟨0, B.positive _⟩).symm
  have hb : Function.Bijective (blockMap B C w) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by simp [hl]⟩
    intro j
    refine ⟨blockIndex B (w.symm (C.index j ⟨0, C.positive j⟩)), ?_⟩
    rw [← hlabel, Equiv.apply_symm_apply, blockIndex_index]
  have he : ConjugatesLevi (F := F) B C w := by
    rw [TotalConjugatingCount.conjugatesLevi_iff]
    intro a b
    rw [hlabel, hlabel, hb.1.eq_iff]
  apply TotalConjugatingCount.shape_ext hl
  intro j
  obtain ⟨i, rfl⟩ := hb.2 j
  rw [TotalConjugatingCount.size_blockMap he]
  exact hB _ _

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    (Z : GLComplex.{u,v} D n) {B : BlockShape n}

/-- At the support degree, all cuts other than the one from the uniform
shape have zero coefficient module, hence zero induced term. -/
theorem other_term_subsingleton (hn : 0 < n) (hB : ∀ i j, B.size i = B.size j)
    (hs : Z.Supported B) (s : Cuts n) (hcard : s.card = B.length - 1) (hne : s ≠ B.cuts) :
    letI := D.topology
    Subsingleton ((diagram D (action D Z.A)).Obj s) := by
  let := D.topology
  obtain ⟨σ,_,hqc,hsub⟩ := hs
  have hl : (shape s).length = B.length := by
    rw [shape_length s hn, hcard, Nat.sub_add_cancel (length_pos_of_pos B hn)]
  have hJ : Subsingleton ((D.normalizedJacquetFunctor (shape s)).obj
      ((D.normalizedParabolicInductionFunctor B).obj σ)) := by
    apply quasicuspidalJacquetVanishing E D n B (shape s) σ hqc
    rintro ⟨R,w,hw⟩
    have he : shape s = B := uniform_shape_eq (F := E.Carrier) hB hl w (by
      rw [hw]
      exact Subgroup.map_le_range _ _)
    exact hne ((BlockShape.cuts_cutEquiv_symm s).symm.trans (congrArg BlockShape.cuts he))
  apply term_subsingleton_of_jacquet E D s Z.A
  exact subsingleton_of_isSubquotient (normalizedJacquetSubquotient p E D n (shape s) _ _ hsub)

/-- For uniform cuspidal support the inclusion of the corresponding cut
exhausts the entire top degree. -/
theorem insertTerm_surjective_of_uniform (hn : 0 < n) (hB : ∀ i j, B.size i = B.size j)
    (hs : Z.Supported B) : letI := D.topology
    Function.Surjective (Z.insertTerm B) := by
  let := D.topology
  let P := diagram D (action D Z.A)
  let t : {s : Cuts n // s.card = B.length - 1} := ⟨B.cuts,B.cuts_card⟩
  intro x
  refine ⟨x t, ?_⟩
  change Pi.single (M := fun s : {s : Cuts n // s.card = B.length - 1} => P.Obj s.1) t (x t) = x
  funext s
  by_cases he : s = t
  · subst s
    exact Pi.single_eq_same _ _
  · let := Z.other_term_subsingleton hn hB hs s.val s.property (fun h => he (Subtype.ext h))
    exact Subsingleton.elim _ _

end Langlands.Endoscopy.TwistedAubert.GLComplex
