import Langlands.Ngo.Nonstandard.StableWeights
import Langlands.Ngo.Counting.SmoothFrobenius

/-! # Lisse comparison from stable torsor stalks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry ProEtale LisseMonodromy
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k] {S : Scheme.{u}}
  (p : S ⟶ Spec (.of k)) (x : S.finitePoints) (M : LisseMonodromy ℓ S k)
  (A B : ℤ → LisseSheaf ℓ S)

section Stalks
variable (E : Type u) [Field E] [Finite E]
  [Fact (ringChar E).Prime] [Fact (ringChar E ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure E)).Prime] [Fact (ringChar (AlgebraicClosure E) ≠ ℓ)]

/-- A graded stalk realized by the translation invariants of a scheme torsor
that is smooth and proper of fixed dimension. The identification includes Frobenius. -/
structure TorsorStalk where
  G : CommGroupScheme (Spec (.of E))
  [group_lft : LocallyOfFiniteType G.X.hom]
  [group_qc : QuasiCompact G.X.hom]
  X : Over (Spec (.of E))
  dim : ℕ
  [space_proper : IsProper X.hom]
  [space_smooth : SmoothOfRelativeDimension dim X.hom]
  a : SchemeAction G.toGrp X
  torsor : IsGeometricTorsor E G a
  stalk (i : ℤ) : StalkSpace (finitePointLift p x) (A i) ≃ₗ[PadicAlgCl ℓ]
    compactCharacterSpace ℓ E G a 1 i
  frobenius (i : ℤ) : (stalk i).conj (M.rep (finitePointLift p x) (A i) (finitePointFrobenius p x)) =
    (stableFrobenius ℓ E G a i).toLinearMap

attribute [local instance] TorsorStalk.group_lft TorsorStalk.group_qc TorsorStalk.space_proper
  TorsorStalk.space_smooth stable_finite

variable {p x M A B E}

theorem TorsorStalk.trace (L : TorsorStalk p x M A E) (i : ℤ) :
    lissePointTrace p x M (A i) =
      LinearMap.trace (PadicAlgCl ℓ) _ (stableFrobenius ℓ E L.G L.a i).toLinearMap := by
  rw [← L.frobenius i, LinearMap.trace_conj']
  rfl

theorem TorsorStalk.trace_eq (L : TorsorStalk p x M A E) (R : TorsorStalk p x M B E)
    (q : finiteTypeIdentityComponent L.G.toGrp ⟶ finiteTypeIdentityComponent R.G.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left] (i : ℤ) :
    lissePointTrace p x M (A i) = lissePointTrace p x M (B i) := by
  have hc := stableCharpoly_eq_of_smooth_proper ℓ E L.G R.G L.a R.a L.dim R.dim
    L.torsor R.torsor q
  rw [L.trace i, R.trace i]
  simpa only [pow_one] using stable_trace_pow_eq ℓ E L.G L.a R.G R.a hc i 1

theorem TorsorStalk.powerTrace (L : TorsorStalk p x M A E) (i : ℤ) (m : ℕ) :
    lissePointPowerTrace p M (A i) x m =
      LinearMap.trace (PadicAlgCl ℓ) _ ((stableFrobenius ℓ E L.G L.a i).toLinearMap ^ m) := by
  let F := M.rep (finitePointLift p x) (A i) (finitePointFrobenius p x)
  have he : (L.stalk i).conjRingEquiv F = (stableFrobenius ℓ E L.G L.a i).toLinearMap :=
    L.frobenius i
  rw [lissePointPowerTrace_eq, ← he, ← map_pow (L.stalk i).conjRingEquiv]
  exact (LinearMap.trace_conj' (F ^ m) (L.stalk i)).symm

theorem TorsorStalk.powerTrace_eq (L : TorsorStalk p x M A E) (R : TorsorStalk p x M B E)
    (q : finiteTypeIdentityComponent L.G.toGrp ⟶ finiteTypeIdentityComponent R.G.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left] (i : ℤ) (m : ℕ) :
    lissePointPowerTrace p M (A i) x m = lissePointPowerTrace p M (B i) x m := by
  have hc := stableCharpoly_eq_of_smooth_proper ℓ E L.G R.G L.a R.a L.dim R.dim
    L.torsor R.torsor q
  rw [L.powerTrace i, R.powerTrace i]
  exact stable_trace_pow_eq ℓ E L.G L.a R.G R.a hc i m

end Stalks

attribute [local instance] TorsorStalk.group_lft

variable [Fact (ringChar k ≠ ℓ)]

/-- At a finite point use the actual residue field for both actions. -/
def TransverseAt : Prop :=
  let E := S.residueField x.1
  let : Finite E := x.2
  let : Algebra k E := (p.residueFieldAlgebraMap x.1).toAlgebra
  let : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E _⟩
  let : Fact (ringChar E ≠ ℓ) := by rw [← Algebra.ringChar_eq k E]; infer_instance
  let : Fact (ringChar (AlgebraicClosure E)).Prime := by
    rw [← Algebra.ringChar_eq E (AlgebraicClosure E)]; infer_instance
  let : Fact (ringChar (AlgebraicClosure E) ≠ ℓ) := by
    rw [← Algebra.ringChar_eq E (AlgebraicClosure E)]; infer_instance
  ∃ (L : TorsorStalk p x M A E) (R : TorsorStalk p x M B E)
    (q : finiteTypeIdentityComponent L.G.toGrp ⟶ finiteTypeIdentityComponent R.G.toGrp),
    IsFinite q.hom.hom.left ∧ Surjective q.hom.hom.left

variable (t : Spec (.of (AlgebraicClosure k)) ⟶ S)

/-- The all-extensions version requires only realization of deck transformations
by twisted points on Galois covers. -/
theorem transverse_common_model_of_twistedPoints [ConnectedSpace S] (hM : M.IsEquivalenceAt t)
    (ht : TwistedPointCondition p) (h : ∀ y, TransverseAt p y M A B) :
    ∃ D : ℤ → LisseSheaf ℓ S, ∀ i, LisseModel M t (A i) (D i) ∧ LisseModel M t (B i) (D i) := by
  refine Classical.axiomOfChoice (β := fun _ : ℤ => LisseSheaf ℓ S)
    (r := fun i D => LisseModel M t (A i) D ∧ LisseModel M t (B i) D) ?_
  intro i
  apply (common_lisseModel_iff_powerTrace p t (fun _ => 0) M (A i) (B i) hM ht).mpr
  intro y m _
  have hy := h y
  unfold TransverseAt at hy
  extract_lets at hy
  obtain ⟨L, R, q, hq, hs⟩ := hy
  exact L.powerTrace_eq R q i m

/-- A common graded semisimplification from geometric hypotheses at finite points. -/
theorem common_lisseModel_of_transverse [ConnectedSpace S] (hM : M.IsEquivalenceAt t)
    (hd : DenseFrobeniusClasses p t) (h : ∀ y, TransverseAt p y M A B) :
    ∃ D : ℤ → LisseSheaf ℓ S, ∀ i, LisseModel M t (A i) (D i) ∧ LisseModel M t (B i) (D i) := by
  refine Classical.axiomOfChoice (β := fun _ : ℤ => LisseSheaf ℓ S)
    (r := fun i D => LisseModel M t (A i) D ∧ LisseModel M t (B i) D) ?_
  intro i
  apply (common_lisseModel_iff_pointTrace p t M (A i) (B i) hM hd).mpr
  intro y
  have hy := h y
  unfold TransverseAt at hy
  extract_lets at hy
  obtain ⟨L, R, q, hq, hs⟩ := hy
  exact L.trace_eq R q i

/-- On a connected regular Noetherian base use the monodromy equivalence
provided by lisse sheaf theory. -/
theorem regular_common_lisseModel_of_transverse [IsLocallyNoetherian S] [CompactSpace S]
    [ConnectedSpace S] [IsRegular S] (hd : DenseFrobeniusClasses p t)
    (h : ∀ y, TransverseAt p y (regularMonodromy ℓ S k) A B) :
    ∃ D : ℤ → LisseSheaf ℓ S, ∀ i, LisseModel (regularMonodromy ℓ S k) t (A i) (D i) ∧
      LisseModel (regularMonodromy ℓ S k) t (B i) (D i) :=
  common_lisseModel_of_transverse p _ A B t (regularMonodromy_equivalence t) hd h

/-- Smooth connected finite type bases supply both density and monodromy. -/
theorem smooth_common_lisseModel_of_transverse [Smooth p] [QuasiCompact p] [ConnectedSpace S]
    (h : ∀ y, TransverseAt p y (smoothMonodromy p ℓ) A B) :
    ∃ D : ℤ → LisseSheaf ℓ S, ∀ i, LisseModel (smoothMonodromy p ℓ) t (A i) (D i) ∧
      LisseModel (smoothMonodromy p ℓ) t (B i) (D i) :=
  transverse_common_model_of_twistedPoints p _ A B t (smoothMonodromy_equivalence p t)
    (twistedPointCondition_of_smooth p) h

end Langlands.Ngo.Nonstandard
