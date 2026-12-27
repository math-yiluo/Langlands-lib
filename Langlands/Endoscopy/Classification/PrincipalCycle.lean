import Langlands.Endoscopy.CoTempered.PairedTrace
import Langlands.HarmonicAnalysis.Distribution.TensorProduct
import Langlands.Endoscopy.SimultaneousTransfer.InductionTrace
import Langlands.BaseChange.CyclicExternalTensorTrace
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof

/-! # Twisted parabolic trace on two exchanged GL blocks -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis BaseChange MeasureTheory SimultaneousTransfer
open scoped Classical TensorProduct
universe u v w i g r o a

namespace PrincipalData
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}
    (L : B.PrincipalData.{u,v,w,i,g,r,o,a} x) (Q : B.PrincipalData.{u,v,w,i,g,r,o,a} y)
    (X : LocalGroup.{g}) [SecondCountableTopology X.X]
    {V : Type r} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ X.X V)

abbrev double : LocalGroup.{g} where
  X := Fin 2 → X.X
  haar := Measure.pi (fun _ : Fin 2 => X.haar)
  identity := ⊤

abbrev repeated := FiniteTensor.external (fun _ : Fin 2 => ρ)

abbrev rotation (V : Type r) [AddCommGroup V] [Module ℂ V] :=
  PiTensorProduct.reindex ℂ (fun _ : Fin 2 => V) (finRotate 2).symm

abbrev model := (L.glGroup.model L.rep).representation

abbrev character : Distribution L.glGroup.X :=
  twistedDistribution L.glGroup.haar L.model L.rep.property L.extension.toLinearMap

abbrev inducing := Induction.BinaryTensor.external (repeated X ρ) Q.model

abbrev operator (V : Type r) [AddCommGroup V] [Module ℂ V] :=
  TensorProduct.map (rotation V).toLinearMap Q.extension.toLinearMap

abbrev levi := (Fin 2 → X.X) × Q.glGroup.X

abbrev measure := (double X).haar.prod Q.glGroup.haar

/-- In coordinates identifying the second GL copy by the duality twist,
the involution exchanges the two copies and twists the middle block. -/
def exchange : MulAut (Q.levi X) where
  toFun z := (fun j => z.1 (finRotate 2 j), Q.twist z.2)
  invFun z := (fun j => z.1 ((finRotate 2).symm j), Q.twist.symm z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_mul' u v := Prod.ext rfl (map_mul Q.twist _ _)

omit [SecondCountableTopology X.X] in
theorem repeated_admissible (hρ : IsAdmissible ρ) : IsAdmissible (repeated X ρ) :=
  FiniteTensor.isAdmissible_external _ fun _ => hρ

omit [SecondCountableTopology X.X] in
theorem inducing_admissible (hρ : IsAdmissible ρ) : IsAdmissible (Q.inducing X ρ) :=
  TwoFactorExternalTensor.admissible _ _ (repeated_admissible X ρ hρ) Q.rep.property

variable [SecondCountableTopology Q.glGroup.X] [SecondCountableTopology L.glGroup.X]

/-- An actual normalized induced model, including compatibility with the
chosen extensions at both principal keys. -/
structure Cycle where
  chart : ParabolicChart (TwistedSpace.ofAut L.twist) (TwistedSpace.ofAut (Q.exchange X))
  involutive : Function.Involutive L.twist
  inclusion : ∀ m, chart.j m = chart.i m
  measures : chart.Iwasawa L.glGroup.haar (Q.measure X)
  root : ∀ m n, (chart.root (m * n) : ℂ) = (chart.root m : ℂ) * chart.root n
  induced : chart.InducedModel (Q.inducing X ρ) L.model (Q.operator V) L.extension.toLinearMap

namespace Cycle
variable {L Q X ρ} (C : L.Cycle Q X ρ)

abbrev constant := C.chart.constantTest 1 continuous_const

/-- Evaluate one product test before summing the parabolic expansion. -/
theorem product (Q : B.PrincipalData.{u,v,w,i,g,r,o,a} y) [SecondCountableTopology Q.glGroup.X]
    (X : LocalGroup.{g}) [SecondCountableTopology X.X] (ρ : Representation ℂ X.X V)
    (hρ : IsAdmissible ρ) (f : Fin 2 → SchwartzBruhat X.X) (z : SchwartzBruhat Q.glGroup.X) :
    twistedDistribution (Q.measure X) (Q.inducing X ρ) (Q.inducing_admissible X ρ hρ)
      (Q.operator V) (SchwartzBruhat.tensor (SchwartzBruhat.piTensor f) z) =
        Character.distribution X.haar ρ hρ (convolutionProduct X.haar f) * Q.character z := by
  have he := CoTempered.PairedExtension.twisted_tensor (double X) Q.glGroup (repeated X ρ)
    Q.model (repeated_admissible X ρ hρ) Q.rep.property (Q.inducing_admissible X ρ hρ)
    (rotation V).toLinearMap Q.extension.toLinearMap (SchwartzBruhat.piTensor f) z
  exact he.trans (congrArg (· * Q.character z) (cyclicExternalTensorTrace X.X X.haar V ρ hρ 1 f))

/-- A finite test expansion on the actual twisted Levi and its contraction
under the product map on the exchanged pair. -/
structure Expansion (X H : LocalGroup.{g}) where
  n : ℕ
  gl : Fin n → Fin 2 → SchwartzBruhat X.X
  core : Fin n → SchwartzBruhat H.X

namespace Expansion
variable {X H : LocalGroup.{g}} (E : Expansion X H)

abbrev test := ∑ j, SchwartzBruhat.tensor (SchwartzBruhat.piTensor (E.gl j)) (E.core j)

def contract := ∑ j, SchwartzBruhat.tensor (convolutionProduct X.haar (E.gl j)) (E.core j)

private theorem add (F : Expansion X H) : ∃ U : Expansion X H, U.test = E.test + F.test := by
  refine ⟨⟨E.n + F.n, Fin.append E.gl F.gl, Fin.append E.core F.core⟩,?_⟩
  simp only [test, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Product expansions exist on the entire test space of the Levi. -/
theorem exists_test (f : SchwartzBruhat ((Fin 2 → X.X) × H.X)) :
    ∃ E : Expansion X H, E.test = f := by
  let P := {f : SchwartzBruhat ((Fin 2 → X.X) × H.X) | ∃ E : Expansion X H, E.test = f}
  have zero : 0 ∈ P := ⟨⟨0,Fin.elim0,Fin.elim0⟩,by simp [test]⟩
  have plus {f g} (a : f ∈ P) (b : g ∈ P) : f + g ∈ P := by
    obtain ⟨E,rfl⟩ := a
    obtain ⟨F,rfl⟩ := b
    exact E.add F
  have pure (u : SchwartzBruhat (Fin 2 → X.X)) : ∀ v : SchwartzBruhat H.X,
      SchwartzBruhat.tensor u v ∈ P := by
    have mem : u ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor
        (X := fun _ : Fin 2 => X.X))) := by rw [SchwartzBruhat.span_piTensor]; trivial
    induction mem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨a,rfl⟩ := ha
      intro v
      exact ⟨⟨1,fun _ => a,fun _ => v⟩, by simp [test]⟩
    | zero =>
      intro v
      change SchwartzBruhat.tensorBilinear.flip v 0 ∈ P
      rwa [map_zero]
    | add a b _ _ ca cb =>
      intro v
      change SchwartzBruhat.tensorBilinear.flip v (a+b) ∈ P
      rw [map_add]
      exact plus (ca v) (cb v)
    | smul c a _ ca =>
      intro v
      change SchwartzBruhat.tensorBilinear.flip v (c • a) ∈ P
      rw [map_smul]
      change c • SchwartzBruhat.tensorBilinear a v ∈ P
      rw [← map_smul]
      exact ca _
  obtain ⟨n,u,v,h⟩ := SchwartzBruhat.exists_tensor_expansion f
  have he : f = ∑ j, SchwartzBruhat.tensor (u j) (v j) := by
    ext ⟨x,y⟩
    simpa using h x y
  rw [he]
  change (∑ j, SchwartzBruhat.tensor (u j) (v j)) ∈ P
  exact Finset.sum_induction _ (fun z => z ∈ P) (fun _ _ => plus) zero (fun j _ => pure _ _)

end Expansion

set_option maxHeartbeats 600000 in
theorem trace (ind : ParabolicChart.InductionTraceStatement.{g,g,r,r}) (hρ : IsAdmissible ρ)
    (f : SchwartzBruhat L.glGroup.X) (d : ℂ) (E : Expansion X Q.glGroup)
    (he : d • C.constant f = E.test) :
    d * L.character f = Distribution.tensor (Character.distribution X.haar ρ hρ) Q.character E.contract := by
  have ht := ind C.chart L.glGroup.haar (Q.measure X) C.involutive C.inclusion C.measures C.root
    (Q.inducing X ρ) L.model (Q.inducing_admissible X ρ hρ) L.rep.property (Q.operator V)
    L.extension.toLinearMap C.induced f (C.constant f) (fun _ => rfl)
  let A := twistedDistribution (Q.measure X) (Q.inducing X ρ) (Q.inducing_admissible X ρ hρ)
    (Q.operator V)
  calc
    d * L.character f = d * A (C.constant f) := congrArg (d * ·) ht
    _ = A E.test := by rw [← he, map_smul, smul_eq_mul]
    _ = _ := by
      rw [Expansion.test, Expansion.contract, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Distribution.tensor_apply_tensor]
      exact product Q X ρ hρ (E.gl j) (E.core j)

end Cycle
end PrincipalData
end Langlands.Endoscopy.Classification.PacketTable
