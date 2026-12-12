import Langlands.Representation.RealReductive.Vogan.CochainSplitDegree
import Langlands.Representation.RealReductive.Vogan.CoinductionDegreeZero

/-! # Derived coinduction after a concentrated first stage -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair

universe u v u' v' u'' v'' w w'

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {K'' : Type u''} [Group K''] [TopologicalSpace K'']
  {L'' : Type v''} [LieRing L''] [LieAlgebra ℂ L''] {S : HarishChandraPair K'' L''}

namespace ModuleCochainComplex

/-- Termwise coinduction preserves the removal of a split first differential. -/
theorem IsRightAdjointComplex.split_tail {i : P.RelativePairHom Q}
    {J : ModuleCochainComplex.{u, v, w} P} {A : ModuleCochainComplex.{u', v', w} Q}
    (h : J.IsRightAdjointComplex i A) (s : SplitFirstDifferential J) :
    ∃ t : SplitFirstDifferential A, s.tail.IsRightAdjointComplex i t.tail := by
  obtain ⟨c, hc, hcd⟩ := h
  let b := s.retraction.comp (c 1)
  have hK k x : b ((A.term 1).groupAction (i.groupHom k) x) = (J.term 0).groupAction k (b x) :=
    (congrArg s.retraction ((hc 1).2.1 k x)).trans (s.intertwines.1 k (c 1 x))
  have hL a x : b ((A.term 1).lieAction (i.lieHom a) x) = (J.term 0).lieAction a (b x) :=
    (congrArg s.retraction ((hc 1).2.2.1 a x)).trans (s.intertwines.2 a (c 1 x))
  obtain ⟨r, ⟨hr, hrEq⟩, _⟩ := (hc 0).2.2.2 (A.term 1) b hK hL
  have hR : r.comp (A.d 0) = LinearMap.id := by
    obtain ⟨f, _, hfUniq⟩ := (hc 0).2.2.2 (A.term 0) (c 0) (hc 0).2.1 (hc 0).2.2.1
    have hId : (A.term 0).Intertwines (A.term 0) LinearMap.id := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have hEq : (c 0).comp (r.comp (A.d 0)) = c 0 := by
      rw [← LinearMap.comp_assoc, hrEq]
      change (s.retraction.comp (c 1)).comp (A.d 0) = _
      rw [LinearMap.comp_assoc, hcd 0, ← LinearMap.comp_assoc, s.retract, LinearMap.id_comp]
    exact (hfUniq _ ⟨hr.comp (A.d_intertwines 0), hEq⟩).trans
      (hfUniq _ ⟨hId, LinearMap.comp_id _⟩).symm
  let t : SplitFirstDifferential A := ⟨r, hr, hR⟩
  have hcKer := coinductionKernels K L K' L' P Q i
    (J.term 1) (J.term 0) (A.term 1) (A.term 0) s.retraction r (c 1) (c 0)
    s.intertwines hr hrEq (hc 1) (hc 0)
  let d : (n : ℕ) → (t.tail.term n).Space →ₗ[ℂ] (s.tail.term n).Space
    | 0 => ModuleRep.kernelCounit (c 1) hrEq
    | n + 1 => c (n + 2)
  refine ⟨t, d, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hcKer
    | succ n => exact hc (n + 2)
  · intro n
    cases n with
    | zero =>
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun (hcd 1) (x : (A.term 1).Space)
    | succ n => exact hcd (n + 2)

end ModuleCochainComplex

private theorem derived_of_concentrated
    {j : Q.RelativePairHom S} {V : ModuleRep.{u', v', w} Q} {H : ModuleRep.{u'', v'', w'} S}
    (a b : ℕ) {J : ModuleCochainComplex.{u', v', w} Q} {A : ModuleCochainComplex.{u'', v'', w} S}
    (hInjective : ∀ k, (J.term k).IsInjective) (hExact : ∀ k, k ≠ a → J.IsExactAt k)
    (hJ : J.IsCohomology a V) (hJA : J.IsRightAdjointComplex j A)
    (hA : A.IsCohomology (b + a) H) : IsDerivedRightAdjointValue j b V H := by
  induction a generalizing J A with
  | zero =>
    have hResolution := ModuleCochainComplex.isInjectiveResolution_of_cohomology_zero
      hInjective (fun k => hExact (k + 1) (Nat.succ_ne_zero k)) hJ
    exact ⟨J, A, hResolution, hJA, hA⟩
  | succ a ih =>
    obtain ⟨s⟩ := ModuleCochainComplex.exists_splitFirstDifferential (hInjective 0)
      (hExact 0 (Ne.symm (Nat.succ_ne_zero a)))
    obtain ⟨t, ht⟩ := hJA.split_tail s
    exact ih (s.tail_injective hInjective)
      (fun k hk => s.tail_exact k (hExact (k + 1) (fun h => hk (Nat.succ.inj h))))
      (s.tail_cohomology a hJ) ht (t.tail_cohomology (b + a) hA)

/-- A concentrated first right-adjoint complex gives a common representative
of the second derived value and the degree-shifted composite value. -/
def CoinductionConcentratedStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K] (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    (K' : Type u') [Group K'] [TopologicalSpace K'] (L' : Type v') [LieRing L'] [LieAlgebra ℂ L']
    (K'' : Type u'') [Group K''] [TopologicalSpace K''] (L'' : Type v'') [LieRing L''] [LieAlgebra ℂ L'']
    (P : HarishChandraPair K L) (Q : HarishChandraPair K' L') (S : HarishChandraPair K'' L'')
    (i : P.RelativePairHom Q) (j : Q.RelativePairHom S)
    (W : ModuleRep.{u, v, w} P) (V : ModuleRep.{u', v', w} Q) (H : ModuleRep.{u'', v'', w'} S)
    (I : ModuleCochainComplex.{u, v, w} P) (J : ModuleCochainComplex.{u', v', w} Q)
    (A : ModuleCochainComplex.{u'', v'', w} S) (a b : ℕ),
    I.IsInjectiveResolution W → I.IsRightAdjointComplex i J →
    (∀ k, k ≠ a → J.IsExactAt k) →
    J.IsCohomology a V → J.IsRightAdjointComplex j A → A.IsCohomology (b + a) H →
      IsDerivedRightAdjointValue j b V H ∧ IsDerivedRightAdjointValue (j.comp i) (b + a) W H

theorem coinductionConcentrated : CoinductionConcentratedStatement.{u, v, u', v', u'', v'', w, w'} := by
  intro K _ _ L _ _ K' _ _ L' _ _ K'' _ _ L'' _ _
    P Q S i j W V H I J A a b hI hIJ hExact hJ hJA hA
  have hInjective (k : ℕ) : (J.term k).IsInjective := by
    obtain ⟨c, hc, _⟩ := hIJ
    exact (hc k).injective (hI.1 k)
  exact ⟨derived_of_concentrated a b hInjective hExact hJ hJA hA,
    ⟨I, A, hI, hIJ.comp hJA, hA⟩⟩

#check CoinductionConcentratedStatement

end Langlands.Archimedean.HarishChandraPair
