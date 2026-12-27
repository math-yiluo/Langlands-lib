import Langlands.Endoscopy.Weighted.OrbitalShifts

/-! # Different root sets in one comparison of stable distributions -/

noncomputable section
open Filter Topology MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.CharZeroLocalField Langlands.LocalField
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm
namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r e l s k m x y z d
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I J : Type} [Fintype I] [Fintype J] {S T : Finset (I → ℤ)} {A B : Tests.{u,v}}

/-- Add walls to the genericity condition, keeping all Levi root lists,
induction maps, coefficients and generators. -/
def WeightedDescent.enlarge (W : WeightedDescent A S) (h : S ⊆ T) : WeightedDescent A T where
  diagram := { W.diagram with within := fun L => (W.diagram.within L).trans h }
  top := W.top
  generators := W.generators
  form := W.form
  target := W.target
  induce := W.induce
  inducedForm := W.inducedForm
  coefficient := W.coefficient
  positive := W.positive

variable {R : Ordinary A} {a : Torus F I → OrbitalTranslation A}
  {C : Type s} [TopologicalSpace C] {p : A.Index → C} {O : OrbitalSpace A p}

theorem WeightedDescent.Realizes.enlarge {W : WeightedDescent A S}
    {f : Torus F I → Module.End ℂ (Dist A)} {ρ : Torus F I → ℝ}
    (hW : W.Realizes R f ρ) (h : S ⊆ T) : (W.enlarge h).Realizes R f ρ := by
  refine ⟨hW.1, hW.2.1, ?_, hW.2.2.2⟩
  intro γ hγ L
  obtain ⟨b, D, hb, hD, he⟩ := hW.2.2.1 γ hγ L
  refine ⟨b, D, hb, hD, ?_⟩
  filter_upwards [he] with r hr hpos
  exact hr (fun α hα => hpos α (h hα))

theorem unitDescent_common [CharZero F] [T2Space C] [LocallyCompactSpace C]
    [TotallyDisconnectedSpace C] (hT : SeparatesConstants F T) (h : S ⊆ T)
    (hU : UnitDescent.{u,v,t,e,s,m,x,y,z} R O S a) :
    ∃ W : WeightedDescent A T, W.Realizes R (fun r => (a r).onDist) coordinateRadius ∧
      ∀ γ, O.OnFiniteOrbits γ → γ ∈ W.space := by
  have hS : SeparatesConstants F S := by
    intro c f hf heq
    apply hT c f (positiveSpan_mono h hf)
    filter_upwards [heq] with r hr hpos
    exact hr (fun α hα => hpos α (h hα))
  obtain ⟨W, hW, cov⟩ := hU.realizes deformationGerms hS
  exact ⟨W.enlarge h, hW.enlarge h, cov⟩

variable {q : B.Index → C} {V : Set B.Index} {D : Auxiliary B}
  {L : AuxiliaryRows D q V} {b : Torus F J → OrbitalTranslation B}
  {S' T' : Finset (J → ℤ)}

theorem AuxiliaryRows.UnitMotion.common [CharZero F] (h : L.UnitMotion.{u,v,t,e,s,m,x,y,z} S' b)
    (hT : SeparatesConstants F T') (hS : S' ⊆ T') :
    (∀ g, ‖(L.O.ω g : ℂ)‖ = 1) ∧ Nonempty (AuxiliaryMotion L T' b) := by
  obtain ⟨a, hr, hc, ha⟩ := h
  obtain ⟨W, hW, cov⟩ := unitDescent_common hT hS ha
  exact ⟨ha.1, ⟨⟨a, hr, hc, W, hW, cov⟩⟩⟩

namespace OrbitalShifts
attribute [local instance] group haar haar'
variable {P : InducedRegular.{u,v,w,t,e,l} F} {H : InducedClasses.{u,v,w,t,e,l,s,k} P}
  [TopologicalSpace P.L.X] [TopologicalSpace P.L.X']
  [IsTopologicalGroup P.L.M'] [MeasurableSpace P.L.M'] [BorelSpace P.L.M']
  (W : OrbitalShifts.{u,v,w,t,e,l,s,k,d} H I J)

theorem classGerms (ha : ∀ g, ‖(H.ordinary.ω g : ℂ)‖ = 1)
    (hl : ∀ n g, ‖((W.rows n).O.ω g : ℂ)‖ = 1) : H.Germs := by
  let _ := H.topIndex
  apply auxiliaryGerms.{u,v,w,t,e,l,s,k}.2.2 F P H
  intro c hc
  obtain ⟨⟨D₀, hM, hD₀⟩, hD⟩ := W.slices c hc
  refine ⟨⟨D₀, hM, hD₀.atClass ha⟩, fun n => ?_⟩
  obtain ⟨Dn, hDn⟩ := hD n
  exact ⟨{ height := (W.rows n).height
           Y := (W.rows n).Y
           p := (W.rows n).p
           O := (W.rows n).O
           d := fun x => (W.rows n).action x ∘ (W.rows n).d
           lift := fun x => (W.rows n).localLift H.q_cont H.dense H.eval_cont x c
           slices := Dn
           regularity := fun x => (hDn x).atClass (hl n) }⟩

variable [SecondCountableTopology P.L.M'] [LocallyCompactSpace P.L.M']

theorem common [CharZero F] (hp : 5 < residueChar F)
    {S₀ : Finset (I → ℤ)} (hs : S₀ ⊆ W.S)
    {S₁ : P.Y → Finset (J → ℤ)} (ht : ∀ n, S₁ n ⊆ W.S')
    (ha : ChartDescent.{u,v,t,e,s,m,x,y,z} P.R H.ordinary S₀ W.A.chart P.L.P W.Z)
    (hl : ∀ n, (W.lift n).Descent.{u,v,t,e,s,k,m,x,y,z} (S₁ n)) :
    H.Germs ∧ Nonempty (InducedShifts H) := by
  let _ := H.topIndex
  let _ := P.top.t2
  let _ := P.top.lc
  let _ := P.top.sc
  have hM : IsClosed (P.M : Set P.R.G) := by
    rw [P.levi]
    exact Set.isClosed_centralizer _
  let _ : LocallyCompactSpace P.M := hM.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : SecondCountableTopology P.M :=
    hM.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨hs₀, ht₀, -⟩ := rootBounds.{t}.2.2 F P.rank P.dim P.bound hp I J W.S W.S' W.D
    W.restricted W.card
  obtain ⟨hI, hJ⟩ := pairedSeparation.{t} F I J W.S W.S' W.D hp hs₀ ht₀
  obtain ⟨a, U, hz, _, hc, src⟩ := W.labels.translations
  have hu := ha.apply a (by intro t f; rw [← hc, U.pull, hz])
  obtain ⟨A, hA, hcov⟩ := unitDescent_common hI hs hu
  obtain ⟨b, _, tgt, cls⟩ := W.M.translations W.B W.presentation W.preserved W.transport
  have aux (n : P.Y) := ((W.lift n).motion (b := b) (fun r j => ⟨cls r j, (tgt r j).2⟩)
    (hl n)).common hJ (ht n)
  have hc' : Continuous (torusMap (F := F) W.D) := continuous_pi fun j => continuous_eval (W.D j)
  refine ⟨W.classGerms hu.1 (fun n => (aux n).1),
    ⟨⟨I, J, W.S, W.S', W.D, W.restricted, W.card, a, b, W.Z, W.M.z.comp (torusMap W.D),
      W.labels.cont, W.M.cont.comp hc', W.labels.central,
      fun r => W.atlas.diagrams (W.compatible r), src,
      fun r => W.atlas.target (W.compatible r) _ (tgt _), W.M.σ, W.M.continuous, cls,
      W.inner, W.geometricAction, A, hA, hcov, ?_⟩⟩⟩
  intro δ hδ n
  obtain ⟨N⟩ := (aux n).2
  exact (auxiliaryRows.{u,v,t,s}.2 F J W.S' P.B H.C (P.aux n) H.q P.L.ambient (W.rows n) b W.M.σ
    N H.q_cont H.dense H.eval_cont W.M.continuous cls W.M.tendsto δ ((H.mem_stable_iff δ).mpr hδ)).2

theorem compare_subsets [CharZero F] (hp : 5 < residueChar F)
    {ι : Type r} (p : ι → InducedRegular.{u,v,w,t,e,l} F)
    (hreg : RegularSupportIdentity (fun i => (p i).L.rows.regular)
      (fun i j => ((p i).sums j).endoscopic) (fun i j => ((p i).sums j).transferred))
    (i : ι) {H : InducedClasses.{u,v,w,t,e,l,s,k} (p i)}
    [TopologicalSpace (p i).L.X] [TopologicalSpace (p i).L.X']
    [IsTopologicalGroup (p i).L.M'] [MeasurableSpace (p i).L.M'] [BorelSpace (p i).L.M']
    [SecondCountableTopology (p i).L.M'] [LocallyCompactSpace (p i).L.M']
    (V : OrbitalShifts.{u,v,w,t,e,l,s,k,d} H I J)
    {S₀ : Finset (I → ℤ)} (hs : S₀ ⊆ V.S)
    {S₁ : (p i).Y → Finset (J → ℤ)} (ht : ∀ n, S₁ n ⊆ V.S')
    (ha : ChartDescent.{u,v,t,e,s,m,x,y,z} (p i).R H.ordinary S₀ V.A.chart (p i).L.P V.Z)
    (hl : ∀ n, (V.lift n).Descent.{u,v,t,e,s,k,m,x,y,z} (S₁ n)) :
    ∀ δ, H.stable.OnFiniteOrbits δ → H.ordinary.OnFiniteOrbits ((p i).L.T.dualMap δ) ∧
      (distributionTower (p i).tower (p i).aux).rE (p i).root (p i).D.coefficient δ =
        (p i).R.r ((p i).L.T.dualMap δ) := by
  obtain ⟨hg, ⟨U⟩⟩ := V.common hp hs ht ha hl
  exact inducedExtension.{u,v,w,t,r,e,l,s,k}.2 F hp ι p hreg i H hg U

end OrbitalShifts
end Langlands.Endoscopy.Weighted.Unramified
