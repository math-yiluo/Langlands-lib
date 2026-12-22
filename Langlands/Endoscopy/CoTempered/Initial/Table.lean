import Langlands.Endoscopy.CoTempered.Initial.Packet
import Langlands.Endoscopy.CoTempered.StarPacketB

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure
open scoped Classical

universe u g r i o w t v k a l h b f s z
variable {W : Type w}

theorem JacquetSpectrum.Top.initialOutput {X : JacquetSpectrum.{w,v,a} W} {σ : X.Rep}
    {c : W} {d : ℕ} (H : X.Top.{w,v,a,i,o,r} σ c d) :
    ∃ M : FullBlock.{w,v,a,i,i,r,r,o,o} X.system σ (X.code σ) (X.jac c d) c d,
      M.Output X.code := by
  let M : FullBlock.{w,v,a,i,i,r,r,o,o} X.system σ (X.code σ) (X.jac c d) c d :=
    ⟨H.ι,H.κ,H.P,H.Q,H.A,H.I,H.J,H.L,H.M,H.s,H.t,H.occ,
      H.sourceCode,by
        intro b n
        change (b,n) ∈ X.param σ ↔ _
        rw [H.sourceParam]
        simp,by
        intro j b n hj
        have e := H.sourceGen j
        rw [hj] at e
        exact e.symm,H.packet,H.rank⟩
  refine ⟨M,H.sourceParam,?_,?_⟩
  · intro m
    change X.power c d σ m = (X.system.deriv c d σ).elim 0 _
    cases he : X.system.deriv c d σ with
    | none => exact H.none_iff.mp he
    | some τ => exact (X.single_eq_some_iff c d σ m τ).mp he
  · intro y
    refine ⟨H.target y,(H.targetCode y).symm,H.targetParam y,?_⟩
    intro j b n hj
    have e := H.targetGen y j
    dsimp only at e
    change shortenLabel (c,d) (H.A.label (H.A.f j)) = (b,n) at hj
    rw [hj] at e
    exact e.symm

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}

namespace JacquetTable
variable (T : JacquetTable B W)

theorem initialBase (σ : T.system.Rep) (c : W) (d : ℕ) (_ : d ≤ 1)
    (hm : (c,d) ∈ T.system.param σ) : AtGenerator.{i} (T.system.gen σ c d) := by
  change AtGenerator (TableOcc.gen T.L σ c d)
  have hj := (TableOcc.mem_param T.L).mp hm
  unfold TableOcc.gen
  split_ifs
  exact ⟨_,_,(B.P σ.key).family,(B.packet σ.key).pairing σ.occ,hj.choose,rfl⟩

theorem initialTop (σ : T.system.Rep) (c : W) (d : ℕ) (hd : 2 ≤ d)
    (hm : (c,d) ∈ T.system.param σ) :
    ∃ M : FullBlock.{w,max o t,max (r+1) g v,i,i,max g (r+1),max g (r+1),o,o}
      T.system σ (T.spectrum.code σ) (T.jac c d) c d, M.Output T.spectrum.code :=
  (T.top σ c d hd hm).some.initialOutput

theorem initialCriterion : T.system.Criterion :=
  checkCriterion T.system T.spectrum.code T.jac T.initialBase T.initialTop

end JacquetTable

private theorem tableNA (G : Type g) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    NonarchimedeanGroup G where
  is_nonarchimedean := by
    intro U h
    obtain ⟨K,_,hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
      Topology.isLocallyProfinite_of_mathlib).2 U h
    exact ⟨K,hK⟩

variable (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
  (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
local notation "Y₀" => fieldData c.X.D.factors.F c.X.D.factors.E

theorem initialTableReduced (hp : T.Previous)
    (A : Equiv.Perm (TableIrr B)) (D' : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    (ha : ∀ b d, 2 ≤ d → AubertDerivative A (T.jac b d) (D' b d))
    (heven : ∀ b d, 2 ≤ d → (b,d) ∈ c.X.φ₀ → 2 ≤ c.X.φ₀.count (b,d) →
      Even (c.X.φ₀.count (b,d)) → T.system.deriv b d D.occ = none →
      Nonempty (PreviousDerivative (T.jac b d) (T.spectrum.code D.occ) (c.X.φ₀.count (b,d))))
    (hexp : letI := (Y₀).topology
            letI := tableNA c.X.D.G₀
            ∀ b d, 2 ≤ d → (b,d) ∈ c.X.φ₀ →
              JacquetExpansion.{u,g,r,max (r+1) g v,f} Y₀ P c.X.D.π₀ (c.X.dim b)
                (-(((d : ℝ)-1)/2)) (D' b d (Finsupp.single (A (T.spectrum.code D.occ)) 1)))
    (hπ : c.X.Almost P) : InitialReduced T.system D.occ := by
  let := (Y₀).topology
  let := tableNA c.X.D.G₀
  refine initialJacquet Y₀ P c.X.D.π₀ hπ c.X.dim T.system D.occ
    (T.spectrum.code D.occ) (A (T.spectrum.code D.occ)) (aubertAction A).toLinearMap T.jac D' ?_
  refine ⟨(aubertAction A).injective,aubertAction_single A _ 1,?_⟩
  have hpar : T.system.param D.occ = c.X.φ₀ := D.param
  intro b d hd hm
  obtain ⟨M,_⟩ := T.initialTop D.occ b d hd hm
  have hv := M.zero_iff T.initialCriterion hd hm
  refine ⟨ha b d hd _,hv,?_,?_⟩
  · intro hk hz
    by_cases he : Even ((T.system.param D.occ).count (b,d))
    · rw [← hpar] at heven
      obtain ⟨H⟩ := heven b d hd hm hk he (hv.mpr hz)
      exact H.nonzero hz
    obtain ⟨H⟩ := hp D.occ b d hd (Nat.not_even_iff_odd.mp he) hz
    exact H.D.nonzero hz
  · rw [hpar] at hm
    exact (hexp b d hd hm).occurs _ _ _ _ _ _

end Langlands.Endoscopy.CoTempered
