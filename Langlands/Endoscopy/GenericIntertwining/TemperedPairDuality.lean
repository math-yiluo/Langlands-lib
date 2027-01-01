import Langlands.Endoscopy.Parameter.DeligneReflection
import Langlands.Endoscopy.GenericIntertwining.CenteredDecomposition
import Langlands.Endoscopy.GenericIntertwining.PairTransport

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Parameter LocalKind
universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {N : ℕ}
    {φ : LRep nonarchimedean (weilSubgroup F E) N}

theorem ConjugatePairEquiv.geometric_of_tempered (h : TemperedL φ) :
    Nonempty (ConjugatePairEquiv (geometricPair.{u,v} F E φ)
      (geometricPair.{u,v} F E φ).dual) := by
  obtain ⟨B, hb⟩ := DeligneReflection.of_tempered.{u,max u v} φ h
  refine ⟨⟨B, ?_, ?_⟩⟩
  · intro w x
    apply LinearMap.ext
    exact hb.weil (geometricNorm F E) w x
  · intro x
    apply LinearMap.ext
    exact hb.monodromy x

theorem ConjugatePairEquiv.artin_of_tempered (h : TemperedL φ) :
    Nonempty (ConjugatePairEquiv (artinFactorPair.{u,v} F E φ)
      (artinFactorPair.{u,v} F E φ).dual) := by
  obtain ⟨e⟩ := ConjugatePairEquiv.geometric_of_tempered.{u,v} h
  exact ⟨e.symm.trans (PairAssembly.orient_neg (geometricPair.{u,v} F E φ) true)⟩

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
