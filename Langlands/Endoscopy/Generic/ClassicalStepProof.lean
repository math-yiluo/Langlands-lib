import Langlands.Endoscopy.Generic.ClassicalStep
import Langlands.Endoscopy.Generic.ComponentProof
import Langlands.Endoscopy.Generic.ConnectedDistribution
import Langlands.Endoscopy.Generic.DescentProof
import Langlands.Endoscopy.Generic.ProductProof
import Langlands.Endoscopy.Generic.RegularTestProof
import Langlands.Endoscopy.Generic.SplitTraceProof

/-! # Strong genericity for a nonsingleton classical packet -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Whittaker Tempered Packet ECR

universe u v w i g r o j b h z e a m p k l

/-- Trace compatibility identifies each identity value with an additive character at zero. -/
theorem ClassicalPacket.trace_one
    {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    (w' : WhittakerDatum F X.G) (i : X.Q.I) :
    (X.d w').value i 1 = 1 := by
  have t := X.trace w' i 0
  change (X.d w').value i (X.equiv w' 1) = (X.labels w').η i 0 at t
  rw [map_one, AddChar.map_zero_eq_one] at t
  exact t

/-- The nonsingleton step of AGIKMS Corollary D.1.3 for a fixed Whittaker datum. -/
theorem classicalStep :
    ClassicalStepStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l} := by
  intro F _ _ _ _ _ C S P X w' ht hp hcard step
  apply component (X.d w').ρ (X.d w').distinct hcard
    (fun i => Nontrivial (functionals w'.U w'.χ (X.Q.π i)))
  -- Lift the component to a sign with nonzero full class.
  intro y hy
  obtain ⟨x, rfl⟩ := (X.equiv w').surjective y
  have hx : x.toAdd ≠ 0 := by
    intro he
    have : x = 1 := congrArg Multiplicative.ofAdd he
    exact hy (this ▸ map_one _)
  let L := X.labels w'
  have lift := (connectedDistribution.{u,v,w,i,g,r,o,b,j,j} P).2.2 L.q L.presents
  obtain ⟨s, hs, hq, hn⟩ := lift.1 x.toAdd hx
  obtain ⟨D, ⟨A⟩, ecr, left, right⟩ := step s hs hn
  obtain ⟨_, lt₁, lt₂, info⟩ := splitDescent ht P s hn D.split
  obtain ⟨hp₁, hp₂, h₀, h₁, h₂⟩ := info hp
  let σ := D.tensor.characters D.pos D.neg
  let labels := fun (r : A.R) (i : D.pos.Q.I × D.neg.Q.I) (x : D.pos.T × D.neg.T) =>
    (D.pos.d (A.plus r)).value i.1 x.1 * (D.neg.d (A.minus r)).value i.2 x.2
  apply regularTest X.μ (D.pos.μ.prod D.neg.μ) X.Q.characters σ A.M w'.U w'.χ
    (fun r => (A.plus r).U.prod (A.minus r).U)
    (fun r => prodCharacter (A.plus r).χ (A.minus r).χ) A.test labels
    (fun i => (X.d w').value i (X.equiv w' x)) (fun _ => 1)
  · intro r i
    dsimp only [labels, Prod.fst_one, Prod.snd_one]
    rw [D.pos.trace_one, D.neg.trace_one, one_mul]
  · -- The induction hypotheses apply at the two data for this orbit.
    intro r
    exact (productStrong (A.plus r).U (A.minus r).U (A.plus r).χ (A.minus r).χ).2
      D.pos.Q.π D.neg.Q.π (D.pos.d (A.plus r)).value (D.neg.d (A.minus r)).value
      (left lt₁ hp₁ (A.plus r)) (right lt₂ hp₂ (A.minus r))
  · -- Turn the tensor relation at the realized length into equality on matching tests.
    intro f f' hM
    obtain ⟨f₀, read, n, t, hm, U, V, _, hu, hv, eval⟩ := A.realize f f' hM
    have eq := splitTrace (X.full w') L x.toAdd s hs hq D.datum
      (D.pos.labels D.pos.w₀) (D.neg.labels D.neg.w₀) h₀ h₁ h₂ f₀ (X.θ f) read
      t (fun b => D.pos.θ (U b)) (fun b => D.neg.θ (V b)) hu hv (ecr n) hm
    simp only [CharacterFamily.weighted, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, one_mul]
    refine Eq.trans ?_ (eq.trans ?_)
    · exact Finset.sum_congr rfl (fun y _ => eval y)
    · apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun c => c * X.θ f i) (X.trace w' i x.toAdd).symm

end Langlands.Endoscopy.Generic
