import Langlands.Endoscopy.CoTempered.StarPacketFamily

/-! # Applying the degree induction to marked packet occurrences -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind

universe u g r i o w t v k a l d

/-- Specialization of the degree induction to the packet family. -/
theorem starPacketFamily : StarPacketFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,d} := by
  intro inductionLaw chain scalar good values mixed one summand V _ _ K B J R Λ S W _ ok
    catalog steps x p D T N y H inRange A parity names
  obtain ⟨f, b, degree, rc, _, _⟩ := good catalog T A names
  let X : StarCaseData.{u,g,r,i,o,w} W :=
    ⟨D, A.blocks names, f, fun z => (names z).1.val, b, degree, A.gl, A.co⟩
  have same : ∀ b n m, (b,n) ∈ X.φ₀ → (b,m) ∈ X.φ₀ → n % 2 = m % 2 := by
    intro z n m hn hm
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hn
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hm
    have ej : A.label names j = z := congrArg Prod.fst hj
    have ek : A.label names k = z := congrArg Prod.fst hk
    have en : B.C.arthurDim ((B.P p.residual).block j) = n := congrArg Prod.snd hj
    have em : B.C.arthurDim ((B.P p.residual).block k) = m := congrArg Prod.snd hk
    rw [← en, ← em]
    exact parity j k (names.symm.injective (ej.trans ek.symm))
  let c : StarPacketCase R S W ok := ⟨x, p, N, y, X, T, H, inRange, rc, same⟩
  refine inductionLaw chain scalar values.2 StarPacketCase.X steps.parabolics
    steps.initial steps.derivatives steps.caseA steps.caseB ?_ c
  intro u hu C hc
  obtain ⟨z, q, N', y', Y, T', M, atKey, acts, lt, spec, comm, compare⟩ := steps.caseC u hu C hc
  exact ⟨Y, M, lt, spec, comm, mixed one summand R q N' y' T' M atKey acts, compare⟩

end Langlands.Endoscopy.CoTempered
