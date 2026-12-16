import Langlands.Endoscopy.ECR.OrdinaryMultiplicity
import Langlands.Representation.Character.CompositionFactorCharacter
import Langlands.Representation.Smooth.IrreducibleGrothendieckProof
import Langlands.VirtualRepresentation.DescentProof

/-! # Ordinary occurrence tests on the exact finite-length Grothendieck group -/

noncomputable section
namespace Langlands.Endoscopy.ECR.OccurrenceTest
open SmoothRep SmoothRep.IrreducibleGrothendieckProof VirtualRepresentation MeasureTheory
open scoped Classical
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] (P : OccurrenceTest.{u,v} G)
    {A : SmoothRep.{0,u,v} ℂ G} {n : ℕ}

/-- The indicator on irreducible isomorphism classes. -/
def weight : IrreducibleIsoClass.{0,u,v} ℂ G → ℤ :=
  Quotient.lift (fun B : IrreducibleObject.{0,u,v} ℂ G => if P.accepts B.val then 1 else 0) (by
    rintro B C ⟨e⟩
    have h : P.accepts B.val ↔ P.accepts C.val :=
      ⟨P.invariant (equivOfIso e), P.invariant (equivOfIso e.symm)⟩
    rw [h])

/-- Sum the indicator against the integral Jordan–Hölder multiplicities. -/
def onK0 : FiniteLengthGrothendieckGroup.{0,u,v} ℂ G →ₗ[ℤ] ℤ :=
  (extend P.weight).comp factorMap

theorem onK0_simple (hi : A.IsIrreducible) (hf : A.HasFiniteLength) :
    P.onK0 (FiniteLengthGrothendieckGroup.ofRepresentation A hf) = if P.accepts A then 1 else 0 := by
  rw [onK0, LinearMap.comp_apply, factorMap_ofRepresentation, compositionFactors_irreducible A hi,
    extend_generator]
  rfl

theorem onK0_series (hf : A.HasFiniteLength) (s : ObjectRepFiltration A.obj n)
    (hs : s.HasSimpleFactors) :
    P.onK0 (FiniteLengthGrothendieckGroup.ofRepresentation A hf) =
      ↑(Finset.univ.filter fun i => P.accepts (gradedSmooth s i)).card := by
  rw [← realize_seriesClass s hs hf, seriesClass, map_sum, map_sum]
  have h (i : Fin n) := realizeIrreducibles_generator_irreducibleIsoClass (gradedSmooth s i)
    (hs i) (hasFiniteLength_of_isIrreducible (hs i))
  have k (i : Fin n) := P.onK0_simple (A := gradedSmooth s i) (hs i)
    (hasFiniteLength_of_isIrreducible (hs i))
  simp only [h, k, Finset.sum_boole]

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {P} (C : P.Counter μ)

/-- Telescope character additivity along an arbitrary ordinary composition series. -/
theorem Counter.on_factors (h : A.IsAdmissible) (s : ObjectRepFiltration A.obj n)
    (hs : s.HasSimpleFactors) :
    C.eval (Character.distribution μ A.representation h) =
      ↑(Finset.univ.filter fun i => P.accepts (gradedSmooth s i)).card := by
  let B (j : Fin (n+1)) := subrepresentation A (s.subrepresentation j)
  have hb (j : Fin (n+1)) : (B j).IsAdmissible := TwistedExtension.sub_adm h _
  let f (j : Fin (n+1)) := C.eval (Character.distribution μ (B j).representation (hb j))
  have hcof := Renard.CompactRepresentation.ProjectionDistribution.compactOpenCofinal (G := G)
  have step (i : Fin n) : f i.succ - f i.castSucc = if P.accepts (gradedSmooth s i) then 1 else 0 := by
    obtain ⟨a,ha⟩ := filtration_step_shortExact s i
    have hg : (gradedSmooth s i).IsAdmissible :=
      ((isAdmissible_iff_of_shortExact hcof a (s.gradedProjection i).hom ha.1 ha.2.1 ha.2.2
        (B i.succ).isSmooth).mp (hb _)).2
    dsimp only [f]
    rw [Character.distribution_eq_add_of_isShortExact μ (B i.castSucc) (B i.succ)
      (gradedSmooth s i) (hb _) (hb _) hg a _ ha, map_add, add_sub_cancel_left,
      C.irreducible _ hg (hs i)]
  have hz : f 0 = 0 := by
    have : Subsingleton (B 0) := by
      dsimp only [B]
      rw [ObjectRepFiltration.subrepresentation_zero]
      change Subsingleton (⊥ : Submodule ℂ A.obj)
      exact Submodule.subsingleton_iff_eq_bot.mpr rfl
    exact (congrArg C.eval (Character.distribution_eq_zero_of_subsingleton μ (B 0) (hb 0))).trans
      (map_zero _)
  have ht : f (Fin.last n) = C.eval (Character.distribution μ A.representation h) := by
    apply congrArg C.eval
    have he : Nonempty ((B (Fin.last n)).representation.Equiv A.representation) := by
      have heq : B (Fin.last n) = subrepresentation A ⊤ :=
        congrArg (subrepresentation A) s.subrepresentation_last
      rw [heq]
      exact ⟨subrepresentationTopEquiv A⟩
    exact Character.distribution_eq_of_equivariant μ _ (hb _) _ h he.some.toLinearEquiv
      he.some.toIntertwiningMap.isIntertwining
  have htelescope : (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
    have hsum := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
    rw [Finset.sum_sub_distrib]
    linear_combination hsum
  simpa only [step, Finset.sum_boole, ht, hz, sub_zero] using htelescope.symm

/-- The counter agrees on every admissible finite-length object with the integral test. -/
theorem Counter.eval_eq_onK0 (h : A.IsAdmissible) (hf : A.HasFiniteLength) :
    C.eval (Character.distribution μ A.representation h) =
      ↑(P.onK0 (FiniteLengthGrothendieckGroup.ofRepresentation A hf)) := by
  obtain ⟨n,s,hs⟩ := MultiplicityAdditivityProof.exists_series hf
  rw [C.on_factors h s hs, P.onK0_series hf s hs, Int.cast_natCast]

end Langlands.Endoscopy.ECR.OccurrenceTest
