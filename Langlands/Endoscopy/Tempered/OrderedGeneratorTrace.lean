import Langlands.Endoscopy.Tempered.GeneratorTrace
import Langlands.Endoscopy.Tempered.DeterminantCovarianceStatement
import Langlands.Endoscopy.Tempered.OrderedTemperedMatchingStatement
import Langlands.Endoscopy.Tempered.ComponentEarlyRows
import Langlands.Endoscopy.CoTempered.ComponentOrderedFibers
import Langlands.Endoscopy.Classification.ResidualTwists

/-! # Generator traces from an ordered parabolic at a tempered key -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
universe u t v k i g r o a l f b d m n

/-- Comparison principles used for the ordered induction at a proper presentation. -/
structure GeneratorPrinciples : Prop where
  fibers : ComponentOrderedFibersStatement.{t,v,k,i,g,r,o,a}
  image : OrderedImageStatement.{t,v,k,i,g,max g r,o,a}
  lifting : OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a}
  ordered : OrderedTemperedMatchingStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,i,i}
  covariance : DeterminantCovarianceStatement.{t,v,k,i,g,max g r,o,a,m,n}

namespace InducedLabels
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x)

/-- Ordered transfer geometry, reflection coordinates, and the determinant
on the parabolic and on the unpaired reflection integrals. -/
structure OrderedGeneratorData : Prop where
  parabolic : ∃ (Λ : Type l) (S : StandardModules.{g,max g r,l} Λ)
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S) (I : OrderedSwap.Reflections B),
    Nonempty (OrderedSwap.Parabolic.{u,t,v,k,i,g,r,o,a,l,f,b,d} I A R q)
  chart : ReflectionChart.{t,v,k,i,g,max g r,o,a,m,n} R q
  sign : ∃ χ : (B.group x).X →* ℂˣ,
    (∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1) ∧
    (∀ z : (R.model q).P, (χ z.val : ℂ) =
      if ((R.model q).project z).2 ∈ (B.group q.residual).identity then 1 else -1) ∧
    ∀ j, B.C.goodType (B.P x).group (q.gl j) → ReflectionIntegral R q χ j

variable {R q}

/-- The lower group is needed only for keys on the residual index. -/
theorem OrderedGeneratorData.tests
    (data : OrderedGeneratorData.{u,t,v,k,i,g,r,o,a,l,f,b,d,m,n} R q)
    (rules : GeneratorPrinciples.{u,t,v,k,i,g,r,o,a,l,f,b,d,m,n})
    (hp : ∀ y, B.Presents y) (ht : x.G.Tempered x.ψ)
    (he : B.C.kind (B.P x).group = .evenO) (endpoint : B.TrivialEndpoint)
    (pos : 0 < q.t) (free : (B.packet x).MultiplicityFree)
    {N : q.Counts} (split : R.Splitting q N) (laws : Laws R q)
    (lower : ∀ z : Key K, z.G = q.residual.G → z.G.Smaller x.G → z.G.Tempered z.ψ →
      B.Paired z ∧ D.ECR2 z ∧ (B.packet z).MultiplicityFree ∧
        (OrderedSwap.Outer B z → B.PairingBijection z ∧ B.EvenAction z)) :
    R.GeneratorTests q := by
  obtain ⟨Λ,S,A,I,⟨C⟩⟩ := data.parabolic
  have hlow : ∀ z : Key K, z.G = q.residual.G → z.G.Smaller x.G → z.G.Tempered z.ψ →
      D.ECR2 z ∧ ∀ h : OrderedSwap.Outer B z, (B.packet z).MultiplicityFree ∧
        OrderedSwap.Fibers.{t,v,k,i,g,r,o,i,i} I z h := by
    intro z eq small temp
    obtain ⟨paired,ecr,hf,rest⟩ := lower z eq small temp
    exact ⟨ecr,fun h => ⟨hf,rules.fibers.1 B I z paired hf (rest h).1 (rest h).2 h⟩⟩
  obtain ⟨central,base,comp,Y,_,lifts,inv,hmatch⟩ :=
    rules.ordered rules.image rules.lifting C pos (hp x) ht (hp _) hlow
  have gen : GeneratorMatching R q C.F Y := by
    intro h
    exact ⟨fun j => ⟨_, (comp _).1 h, hmatch 1 (Packet.e j)⟩,
      fun j _ => ⟨_, (comp _).1 h, hmatch (q.reflGen j).2 0⟩⟩
  let p := q.proper pos
  have res := (p.tempered_factors (hp x) (hp _) ht).1
  have mult := (lower q.residual rfl p.smaller res).2.2.1
  obtain ⟨χ,hχ,hP,hint⟩ := data.sign
  have transport := rules.covariance R q C.F Y (central he) χ pos (hp x) ht (hp _)
    (p.residual_kind.trans he) mult (fun z eq small temp => (hlow z eq small temp).1)
    lifts inv (fun _ => endpoint) base hχ hP gen laws.unit data.chart hint
  exact transport.generatorTests hχ
    (fun c => Operators.pairedOp_one (laws.unit c) (laws.multiply c)) split free

end InducedLabels
end Langlands.Endoscopy.Tempered
