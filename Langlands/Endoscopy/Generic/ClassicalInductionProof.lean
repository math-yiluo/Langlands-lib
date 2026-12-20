import Langlands.Endoscopy.Generic.ClassicalInduction
import Langlands.Endoscopy.Generic.ClassicalStepProof
import Langlands.Endoscopy.Generic.SingletonApplicationProof

/-! # Classical induction from the singleton and proper branches -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Packet ECR ECR.Parabolic Whittaker Tempered

universe u v w i g r o j b h z e a m p k l t q y

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    (w' : WhittakerDatum F X.G)

/-- A singleton packet on a trivial group is generic at every Whittaker datum. -/
private theorem trivialGroup (h : Subsingleton X.G) (hc : Fintype.card X.Q.I = 1) :
    X.GenericAt w' := by
  obtain ⟨i, hall⟩ := Fintype.card_eq_one_iff.mp hc
  refine ⟨i, ?_, fun j _ => hall j, ?_⟩
  · change Nontrivial (functionals w'.U w'.χ (X.Q.π i))
    have hs := (Representation.irreducible_iff_isSimpleModule_asModule _).mp (X.Q.irr i)
    have : Nontrivial (X.Q.V i) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ X.G) (X.Q.π i).asModule
    have ht : functionals w'.U w'.χ (X.Q.π i) = ⊤ := by
      apply top_unique
      intro ℓ _ n v
      rw [Subsingleton.elim n 1]
      simp
    rw [ht, Submodule.nontrivial_iff_ne_bot]
    exact top_ne_bot
  · intro s
    obtain ⟨x, rfl⟩ := (X.equiv w').surjective s
    obtain ⟨j, hj⟩ := X.onto w' 0
    rw [hall j] at hj
    exact (X.trace w' i x.toAdd).trans (congrArg (fun f : AddChar (X.labels w').B ℂ =>
      f x.toAdd) hj)

set_option maxHeartbeats 1600000 in
/-- AGIKMS Corollary D.1.3 for a family closed under the proper splittings:
strong induction on the standard dimension, with the singleton case from the
principal comparison and the nonsingleton case from the classical step. -/
theorem classicalInduction :
    ClassicalInductionStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l,t,q,y} := by
  have base : SingletonApplicationStatement.{u,v,w,i,g,r,o,t,a,h,0,0,m,p,b,j,z,q,y,b,e,k} :=
    smoothConjecture_of_principal
  have step : ClassicalStepStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l} := classicalStep
  intro F _ _ _ _ _ C S family ht single proper P
  generalize hd : C.dimension P.blocks = d
  induction d using Nat.strong_induction_on generalizing P with
  | h d ih =>
    intro hp X hx w'
    rcases (Nat.succ_le_of_lt (Fintype.card_pos (α := X.Q.I))).eq_or_lt with hc | hc
    · have hc : Fintype.card X.Q.I = 1 := hc.symm
      rcases single P hp X hx hc w' with h | ⟨L, input, ecr⟩
      · exact trivialGroup X w' h hc
      obtain ⟨p₀, hp₀, E, input⟩ := input
      let := E.canonicalNormedField
      let := E.canonicalValuativeRel
      let : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
      obtain ⟨alg, σ, hσ, ψ, hψ, n, _, ν, hν, ρ, hadm, hirr, htemp, W, R, V, Y,
        vtop, ytop, O, oFin, J, jFin, A, B, c, d₀, z₀, a₀, r₀, j₀, hr, hd₀,
        ha, hb, hA, hB, hadj, htrans, hV, hMW⟩ := input
      have far : P.sArthur = 0 := by
        have ha (j : P.I) : C.arthurDim (P.block j) = 1 := by
          apply hp
          exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
            (Multiset.mem_map_of_mem _ (by simp)))))
        simp [Parameter.sArthur, ha]
      let M := X.labels w'
      exact base X.μ w' (X.Q.relabel w' (X.d w')) (X.full w') L M.q (X.equiv w') M.η M.ρ
        p₀ E σ hσ ψ hψ n ν ρ hadm hirr htemp W R A B c d₀ z₀ a₀ r₀ j₀ hc (.inl (X.onto w'))
        (X.trace w') M.presents far M.pairing hr ecr hd₀ ha hb hA hB hadj htrans hV hMW
    · apply step X w' ht hp hc
      intro s hs hn
      obtain ⟨D, A, ecr, hpos, hneg⟩ := proper P hp X hx hc w' s hs hn
      refine ⟨D, A, ecr, ?_, ?_⟩
      · intro lt h₁
        exact ih _ (lt.trans_eq hd) _ rfl h₁ D.pos hpos
      · intro lt h₂
        exact ih _ (lt.trans_eq hd) _ rfl h₂ D.neg hneg

end Langlands.Endoscopy.Generic
