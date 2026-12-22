import Langlands.Endoscopy.CoTempered.VirtualGammaProof
import Langlands.Endoscopy.Parameter.LocalWeilDeligne
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Endoscopy.Parameter.DirectSumLProof
import Langlands.LocalFactor.WeilDeligneEulerSum
import Langlands.LocalFactor.CommonClosureIntermediateWeil

/-! # From a trace sum to a sum of geometric pairs -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.LocalFactor CommonClosure Langlands.Weil.Local
open WeilDeligneRepresentation Matrix
universe u t
set_option maxHeartbeats 1600000

/-- Pull an L-parameter back along a change of Weil coordinates. -/
def changeWeil {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {n : ℕ} (s : G ≃ₜ* H) (φ : LRep nonarchimedean H n) : LRep nonarchimedean G n := by
  refine ⟨φ.val.comp (s.toMonoidHom.prodMap (MonoidHom.id SL₂)),
    fun w => φ.property.1 (s w),φ.property.2.1.comp s.continuous,?_⟩
  intro i j
  obtain ⟨q,hq⟩ := φ.property.2.2 i j
  refine ⟨q,fun b => ?_⟩
  change (φ.val (s 1,b)).val i j = _
  rw [map_one]
  exact hq b

namespace TraceSum
variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p}
    {k n : ℕ} {d : Fin k → ℕ} (e : (Σ i, Fin (d i)) ≃ Fin n)

private theorem block_apply (B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (v : Fin n → ℂ) (i : Fin k) (a : Fin (d i)) :
    (reindex e e (blockDiagonal' B)).mulVec v (e ⟨i,a⟩) =
      (B i).mulVec (fun b => v (e ⟨i,b⟩)) a := by
  simp only [mulVec,dotProduct]
  rw [← Equiv.sum_comp e,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp only [reindex_apply,submatrix_apply,Equiv.symm_apply_apply,blockDiagonal'_apply_eq]
  · intro j _ hji
    simp [reindex_apply,blockDiagonal'_apply_ne _ _ _ hji.symm]
  · simp

variable (φ : LRep nonarchimedean (localWeilGroup K) n)
    (X : ∀ i, LRep nonarchimedean (localWeilGroup K) (d i))
    (h : ∀ z, (φ.val z).val = reindex e e (blockDiagonal' fun i => ((X i).val z).val))

include h in
private theorem nilpotent_eq : deligneMonodromy φ =
    reindex e e (blockDiagonal' fun i => deligneMonodromy (X i)) := by
  ext a b
  obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective b
  by_cases hij : i = j
  · subst j
    simp only [deligneMonodromy,of_apply,rootAction,h,reindex_apply,submatrix_apply,
      Equiv.symm_apply_apply,blockDiagonal'_apply_eq]
  · simp [deligneMonodromy,rootAction,h,reindex_apply,blockDiagonal'_apply_ne _ _ _ hij]

private def gather : ULift.{t} (Fin n → ℂ) ≃ₗ[ℂ] (∀ i, ULift.{t} (Fin (d i) → ℂ)) where
  toFun v i := ⟨fun a => v.down (e ⟨i,a⟩)⟩
  invFun w := ⟨fun a => (w (e.symm a).1).down (e.symm a).2⟩
  left_inv := by intro v; apply ULift.ext; funext a; simp
  right_inv := by
    intro w
    funext i
    apply ULift.ext
    funext a
    exact congrArg (fun z : Σ i, Fin (d i) => (w z.1).down z.2) (e.symm_apply_apply ⟨i,a⟩)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

include h in
/-- A literal block diagonal gives the corresponding sum in the chosen carrier universe. -/
def diagonalEquiv : WeilDeligneRepresentation.Equiv (localWDPair.{u,t} K φ)
    (directSum fun i => localWDPair.{u,t} K (X i)) := by
  let D := WeilDeligne.directSumCoord fun i => localWDPair.{u,t} K (X i)
  let f : localWDPair.{u,t} K φ ≃ₗ[ℂ] directSum (fun i => localWDPair.{u,t} K (X i)) :=
    (gather e).trans D.symm
  refine ⟨Representation.Equiv.mk f ?_,?_⟩
  · intro w
    apply LinearMap.ext
    intro (v : ULift.{t} (Fin n → ℂ))
    apply D.injective
    funext i
    apply ULift.ext
    funext a
    let z := (w,(localGeometricNorm K).diagonal w)
    change (φ.val z).val.mulVec v.down (e ⟨i,a⟩) =
      ((X i).val z).val.mulVec (fun b => v.down (e ⟨i,b⟩)) a
    rw [h,block_apply]
  · apply LinearMap.ext
    intro (v : ULift.{t} (Fin n → ℂ))
    apply D.injective
    funext i
    apply ULift.ext
    funext a
    change (deligneMonodromy φ).mulVec v.down (e ⟨i,a⟩) =
      (deligneMonodromy (X i)).mulVec (fun b => v.down (e ⟨i,b⟩)) a
    rw [nilpotent_eq e φ X h,block_apply]

variable (F : PadicField.{u} p) (E : Extension F)

/-- A full character identity gives an equivalence of genuine geometric pairs. -/
theorem of_trace (Y : ∀ i, LRep nonarchimedean (localWeilGroup (E.asPadicField (p := p))) (d i))
    (ψ : LRep nonarchimedean (localWeilGroup (E.asPadicField (p := p))) (∑ i, d i))
    (ht : ∀ w b, trace (ψ.val (w,b)).val = ∑ i, trace ((Y i).val (w,b)).val) :
    Nonempty (WeilDeligneRepresentation.Equiv
      (directSum fun i => localWDPair.{u,t} _ (Y i)) (localWDPair.{u,t} _ ψ)) := by
  let e : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) := Fintype.equivOfCardEq (by simp)
  obtain ⟨ρ,hρ⟩ := directSumL Y e
  let s := standaloneWeilEquiv F E
  have hs := (completeReducibility F E (∑ i, d i)).1
  have he : lClassOf (changeWeil s.symm ρ) = lClassOf (changeWeil s.symm ψ) := by
    apply StandardParameter.class_eq_of_character_eq (hs _) (hs _)
    rintro ⟨w,b⟩
    change trace (ρ.val (s.symm w,b)).val = trace (ψ.val (s.symm w,b)).val
    rw [ht,hρ,← trace_blockDiagonal']
    exact Equiv.sum_comp e.symm (fun z => (blockDiagonal' fun i =>
      ((Y i).val (s.symm w,b)).val) z z)
  obtain ⟨g,hg⟩ := Quotient.exact he
  have hu : ∀ z, g * ρ.val z = ψ.val z * g := by
    rintro ⟨w,b⟩
    have hh : g * ρ.val (s.symm (s w),b) = ψ.val (s.symm (s w),b) * g := hg (s w,b)
    rwa [s.symm_apply_apply] at hh
  refine ⟨(diagonalEquiv e ρ Y hρ).symm.trans ?_⟩
  exact wdPairEquiv _ ρ _ _ _ ψ g hu

end TraceSum
end Langlands.Endoscopy.CoTempered.MixedOperators
