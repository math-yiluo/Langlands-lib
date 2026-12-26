import Langlands.Endoscopy.Classification.BinaryTransfer
import Langlands.Endoscopy.Classification.BinaryCharactersProof
import Langlands.Endoscopy.Classification.LocalAubertTransfer
import Langlands.Representation.Hecke.ActionProjection
import Langlands.Automorphic.Unramified.MatrixTraceGeneratingSeriesProof
import Langlands.Cohomology.Weights.PowerSums
import Langlands.Endoscopy.ECR.SupportedBranching

/-! # Recovery of torus weights by power traces -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Parameter LocalKind Langlands.Hecke

universe u v w i g r o a

namespace BinaryTrace

section Spectrum
variable {T V : Type*} [Group T] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem power_trace (A : Module.End ℂ V) (k : ℕ) :
    LinearMap.trace ℂ V (A ^ k) = (A.charpoly.roots.map fun z => z ^ k).sum := by
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.toMatrix_pow,
    Automorphic.Unramified.trace_pow_eq_sum_roots_charpoly_pow, LinearMap.charpoly_toMatrix]

private theorem mem_roots (A : Module.End ℂ V) (z : ℂ) :
    z ∈ A.charpoly.roots ↔ A.HasEigenvalue z := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Module.End.hasEigenvalue_iff_isRoot_charpoly]

private theorem zero_not_mem (ρ : Representation ℂ T V) (t : T) :
    (0 : ℂ) ∉ (ρ t).charpoly.roots := by
  intro h
  obtain ⟨x,hx⟩ := ((mem_roots _ _).mp h).exists_hasEigenvector
  have he := congrArg (ρ t⁻¹) hx.apply_eq_smul
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    zero_smul, map_zero] at he
  exact hx.2 he

/-- An ordinary sum of traces retains every eigenvalue in the family. -/
theorem trace_sum_spectrum {I : Type*} [Fintype I] {M : I → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ i, FiniteDimensional ℂ (M i)]
    (ρ : ∀ i, Representation ℂ T (M i)) (σ : Representation ℂ T V)
    (h : ∀ t, ∑ i, LinearMap.trace ℂ (M i) (ρ i t) = LinearMap.trace ℂ V (σ t))
    (i : I) (t : T) (z : ℂ) (hz : Module.End.HasEigenvalue (ρ i t) z) :
    Module.End.HasEigenvalue (σ t) z := by
  let s := (Finset.univ : Finset I).val.bind fun j => (ρ j t).charpoly.roots
  have he : s = (σ t).charpoly.roots := by
    refine Cohomology.Weights.multiset_eq_of_eventual_powerSums_eq (N := 0) ?_
      (zero_not_mem σ t) ?_
    · intro h0
      obtain ⟨j, _, hj⟩ := Multiset.mem_bind.mp h0
      exact zero_not_mem (ρ j) t hj
    · intro k _
      unfold s
      rw [Multiset.map_bind, Multiset.sum_bind]
      simpa only [map_pow, power_trace, Finset.sum] using h (t ^ k)
  rw [← mem_roots, ← he]
  exact Multiset.mem_bind.mpr ⟨i, Finset.mem_univ i, (mem_roots _ _).mpr hz⟩
end Spectrum

section Level
variable {H : LocalGroup.{g}} (ha : H.AbelianIndexTwo)
    {K : OpenSubgroup H.X} (hle : K ≤ H.identity) (j : H.Irr.{g,r})

abbrev space (K : OpenSubgroup H.X) (j : H.Irr.{g,r}) :=
  fixedVectors (H.model j).representation K.toSubgroup

instance finite_space (K : OpenSubgroup H.X) (j : H.Irr.{g,r}) :
    FiniteDimensional ℂ (space K j) := j.property.2 K

/-- The torus action preserves each level inside the torus. -/
def action (ha : H.AbelianIndexTwo) (hle : K ≤ H.identity) (j : H.Irr.{g,r}) :
    Representation ℂ H.identity.toSubgroup (space K j) where
  toFun t := ((H.model j).representation t.val).restrict (by
    intro v hv s
    let ρ := (H.model j).representation
    change ρ s.val (ρ t.val v) = ρ t.val v
    have he : s.val * t.val = t.val * s.val :=
      congrArg Subtype.val (ha.2 ⟨s.val,hle s.property⟩ t)
    rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply,
      show ρ s.val v = v from hv s])
  map_one' := by
    ext v
    change (H.model j).representation 1 v.val = v.val
    rw [map_one, Module.End.one_apply]
  map_mul' s t := by
    ext v
    change (H.model j).representation (s.val * t.val) v.val = _
    rw [map_mul]
    rfl

include ha hle in
theorem torus_trace (hk : IsCompact (K : Set H.X)) (t : H.identity.toSubgroup) :
    H.theta j (H.torusTest K hk hle t).val = LinearMap.trace ℂ _ (action ha hle j t) := by
  let ρ := (H.model j).representation
  let P := fixedProjection H.haar ρ j.property.1 K hk
  let A := action ha hle j t
  let f := (H.torusTest K hk hle t).val
  change Character.distribution H.haar ρ j.property f = _
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_of_factorization _ P
    ((space K j).subtype.comp A) (by
      apply LinearMap.ext
      intro v
      exact integratedAction_leftTranslate H.haar ρ j.property.1 t.val
        (HeckeAlgebra.normalizedIndicator H.haar K hk) v)]
  congr 1
  exact LinearMap.ext (fun v => fixedProjection_fixed H.haar ρ j.property.1 K hk (A v))

end Level

/-- At a level where a given occurrence has fixed vectors, their common
eigenline contributes to the total power traces with positive multiplicity. -/
theorem line_of_trace {H : LocalGroup.{g}} (ha : H.AbelianIndexTwo)
    {I : Type o} [Fintype I] (c : I → H.Irr.{g,r})
    {T V : Type*} [Group T] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : T →* H.identity.toSubgroup) (σ : Representation ℂ T V)
    (ht : ∀ J : OpenSubgroup H.X, ∃ (K : OpenSubgroup H.X)
      (hk : IsCompact (K : Set H.X)) (hle : K ≤ H.identity), K ≤ J ∧
        ∀ t, ∑ j, H.theta (c j) (H.torusTest K hk hle (η t)).val =
          LinearMap.trace ℂ V (σ t)) (i : I) :
    ∃ χ : H.identity.toSubgroup →* ℂˣ, H.ContainsLine (c i) χ ∧
      ∀ t, Module.End.HasEigenvalue (σ t) (χ (η t) : ℂ) := by
  let ρ := (H.model (c i)).representation
  have hi : ρ.IsIrreducible := (c i).val.exists_eq.choose_spec.1
  have : Nontrivial (H.model (c i)) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ H.X) ρ.asModule
  obtain ⟨x,hx⟩ := exists_ne (0 : H.model (c i))
  obtain ⟨J,hJ⟩ := (c i).property.1 x
  obtain ⟨K,hk,hle,hK,htr⟩ := ht J
  have hv : x ∈ space K (c i) := fun k => hJ ⟨k.val, hK k.property⟩
  have : Nontrivial (space K (c i)) :=
    ⟨⟨⟨x,hv⟩,0,fun e => hx (congrArg Subtype.val e)⟩⟩
  let R := fun j => action ha hle (c j)
  have hc : ∀ s t, Commute (R i s) (R i t) := by
    intro s t
    change R i s * R i t = R i t * R i s
    rw [← map_mul, ← map_mul, ha.2 s t]
  obtain ⟨v,hv0,he⟩ := EndomorphismBound.exists_common_eigenvector (R i) hc
  obtain ⟨χ,hχ⟩ := EndomorphismBound.exists_character_of_forall_eigen (R i) hv0 he
  refine ⟨χ, ⟨v.val, fun e => hv0 (Subtype.ext e),
    fun s => congrArg Subtype.val (hχ s)⟩, ?_⟩
  intro t
  apply trace_sum_spectrum (M := fun j => ↥(space K (c j)))
    (fun j => (R j).comp η) σ _ i t
  · exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr (hχ _),hv0⟩
  · intro s
    rw [← htr]
    exact Finset.sum_congr rfl fun j _ => (torus_trace ha hle (c j) hk (η s)).symm

end BinaryTrace

theorem binaryTransfer : BinaryTransferStatement.{u,v,w,i,g,r,o,a} := by
  intro p hp F L e ψ ht ha h1 hb
  have hl : L.BinaryLines F e ψ := by
    let B := L.table none
    let x := (binaryIndex F).key ψ
    let H := B.group x
    obtain ⟨D,A,hA,h⟩ := hb
    let η : localWeilGroup F →* H.identity.toSubgroup :=
      D.identify.toMonoidHom.comp (D.chart.toMonoidHom.comp (reciprocityHom F e))
    let r : localWeilGroup F →* ComplexGL 2 :=
      A.val.comp ((MonoidHom.inl _ SL₂).comp (weilIn nonarchimedean _))
    let σ : Representation ℂ (localWeilGroup F) (ULift.{0} (Fin 2 → ℂ)) :=
      (wdCoordinates.{0} 2).toMonoidHom.comp ((Units.coeHom _).comp r)
    refine ⟨D,A,hA,BinaryTrace.line_of_trace ha (B.packet x).label η σ ?_⟩
    intro J
    obtain ⟨K,hk,hle,hK,hgl⟩ := h J
    refine ⟨K,hk,hle,hK,?_⟩
    intro w
    obtain ⟨f,hf,he⟩ := hgl w
    let test := H.torusTest K hk hle (η w)
    have hθ := h1 f test hf
    have hs : (B.P x).sArthur = 0 := PacketTable.sArthur_eq_zero (L.presents none x) ht
    have hsum := B.S.distribution_shift (B.packet x) 0 test.val
    simp only [hs, zero_add, map_zero, AddChar.map_zero_eq_one, one_mul] at hsum
    rw [hθ] at he
    exact hsum.symm.trans he
  exact ⟨hl,binaryCharacters.2.2 F L e ψ ha hl⟩

end Langlands.Endoscopy.Classification
