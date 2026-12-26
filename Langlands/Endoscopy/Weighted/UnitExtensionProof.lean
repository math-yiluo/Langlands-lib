import Langlands.Endoscopy.Weighted.UnitExtension
import Langlands.Endoscopy.Weighted.AuxiliaryGermsProof
import Langlands.Endoscopy.Weighted.AuxiliaryRowsProof
import Langlands.Endoscopy.Weighted.DeformationGermsProof
import Langlands.Endoscopy.Weighted.InducedExtensionProof
import Langlands.Endoscopy.Weighted.LocalDeformationReduction
import Langlands.Endoscopy.Weighted.OrbitalSlicesProof
import Langlands.Endoscopy.Weighted.OrbitValuesProof
import Langlands.Endoscopy.Weighted.RootBoundsProof

/-! # The distribution identity from twisted unit orbital integrals: the proof -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r e l s k m x y z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance] UnitShifts.finiteI UnitShifts.finiteJ

/-- With a unitary character, the point formulas give generation by actual
orbital integrals, so the unit data are slice data at the class. -/
theorem LeviSlices.UnitData.atClass {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] {p : A.Index → Y}
    {R : Ordinary A} {O : OrbitalSpace A p} {D : LeviSlices.{u,v,s,e} R O} {c : Y}
    (hω : ∀ g, ‖(O.ω g : ℂ)‖ = 1) (hD : D.UnitData.{u,v,t,e,l,s} F c) : D.AtClass c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, Δ, hΔc, hΔ0, hev⟩ := hD
  refine orbitalSlices.{u,v,s,e,t,l}.2.2 F A Y p R O D c
    ⟨h1, h2, h3, h4, h5, h6, Δ, hΔc, hΔ0, ?_⟩
  filter_upwards [hev] with y hy
  exact ⟨hy.1, (orbitValues.{u,v,s,t,l,e}.2.2.2 A Y p O hω).2 F R D Δ y hy.2⟩

/-- A unit descent yields a weighted descent realizing the ordinary form
under the translations and containing every distribution of finite orbital
support. -/
theorem UnitDescent.realizes (hG : DeformationGermsStatement.{u,v,t,s,e,m,x,y,z})
    [CharZero F] {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] {p : A.Index → Y} {I : Type}
    [Fintype I] {R : Ordinary A} {O : OrbitalSpace A p} {S : Finset (I → ℤ)}
    {a : Torus F I → OrbitalTranslation A} (hS : SeparatesConstants F S)
    (h : UnitDescent.{u,v,t,e,s,m,x,y,z} R O S a) :
    ∃ W : WeightedDescent A S, W.Realizes R (fun x => (a x).onDist) coordinateRadius ∧
      ∀ γ, O.OnFiniteOrbits γ → γ ∈ W.space := by
  obtain ⟨hω, W, _, _, _, T, htop, horb, hval⟩ := h
  refine ⟨W, ?_, (orbitValues.{u,v,s,0,0,0}.2.2.2 A Y p O hω).1 I S W hval⟩
  have hR := (hG F I S hS A W T _ horb).2.2.1
  rwa [htop] at hR

/-- MW II.4.4–8, given the ordinary unit germs from the two deformations. -/
theorem unitExtension_of (hG : DeformationGermsStatement.{u,v,t,s,e,m,x,y,z}) :
    UnitExtensionStatement.{u,v,w,t,r,e,l,s,k,m,x,y,z} := by
  intro F _ _ _ _ _ hp ι p hreg i H U δ hδ
  let _ : TopologicalSpace (p i).B.Index := H.topIndex
  obtain ⟨hs, ht, -⟩ := rootBounds.{t}.2.2 F (p i).rank (p i).dim (p i).bound hp U.I U.J U.S
    U.S' U.D U.restricted U.card
  obtain ⟨hsepI, hsepJ⟩ := pairedSeparation.{t} F U.I U.J U.S U.S' U.D hp hs ht
  have hωA : ∀ g, ‖(H.ordinary.ω g : ℂ)‖ = 1 := U.descent.1
  obtain ⟨W, hW, hcov⟩ := UnitDescent.realizes hG hsepI U.descent
  -- the auxiliary shifts
  have haux : ∀ δ, H.stable.OnFiniteOrbits δ → ∀ n,
      ((p i).aux n).ShiftData U.S' coordinateRadius (fun x => (U.b x).onDist) δ := by
    intro δ hδ n
    obtain ⟨a', hrows, hcomm, hdesc⟩ := U.motion n
    obtain ⟨W', hW', hcov'⟩ := UnitDescent.realizes hG hsepJ hdesc
    let M : AuxiliaryMotion (U.rows n) U.S' U.b :=
      { a := a', rows := hrows, commute := hcomm, W := W', ordinary := hW', covers := hcov' }
    exact (auxiliaryRows.{u,v,t,s}.2 F U.J U.S' (p i).B H.C ((p i).aux n) H.q (p i).L.ambient
      (U.rows n) U.b U.σ M H.q_cont H.dense H.eval_cont U.continuous U.classes U.at_one δ
      ((H.mem_stable_iff δ).mpr hδ)).2
  -- the equisingular slices
  have hslices : H.Slices := by
    intro c hc
    obtain ⟨⟨D0, hM, hD0⟩, hD⟩ := U.slices c hc
    refine ⟨⟨D0, hM, hD0.atClass hωA⟩, fun n => ?_⟩
    obtain ⟨Dn, hDn⟩ := hD n
    obtain ⟨-, -, -, hωn, -⟩ := U.motion n
    have hT := auxiliaryRows.{u,v,t,s}.1 (p i).B H.C ((p i).aux n) H.q (p i).L.ambient
      (U.rows n) H.q_cont H.dense H.eval_cont
    exact ⟨{ height := (U.rows n).height
             Y := (U.rows n).Y
             p := (U.rows n).p
             O := (U.rows n).O
             d := fun x => (U.rows n).action x ∘ (U.rows n).d
             lift := fun x => (hT.2 x).2.2 c
             slices := Dn
             regularity := fun x => (hDn x).atClass hωn }⟩
  have hgerms : H.Germs := auxiliaryGerms.{u,v,w,t,e,l,s,k}.2.2 F (p i) H hslices
  exact inducedExtension.{u,v,w,t,r,e,l,s,k}.2 F hp ι p hreg i H hgerms
    { I := U.I
      J := U.J
      S := U.S
      S' := U.S'
      D := U.D
      restricted := U.restricted
      card := U.card
      a := U.a
      b := U.b
      z := U.z
      z' := U.z'
      cont := U.cont
      cont' := U.cont'
      central := U.central
      diagrams := U.diagrams
      source := U.source
      target := U.target
      σ := U.σ
      continuous := U.continuous
      classes := U.classes
      inner := U.inner
      geometricAction := U.geometricAction
      W := W
      ordinary := hW
      covers := hcov
      auxiliary := haux } δ hδ

/-- MW II.4.4–8: under the unit shift hypotheses, the regular identity gives finite
orbital support of the transfer and equality of the two weighted forms on stable
distributions of finite orbital support. -/
theorem unitExtension : UnitExtensionStatement.{u,v,w,t,r,e,l,s,k,m,x,y,z} :=
  unitExtension_of deformationGerms

end Langlands.Endoscopy.Weighted.Unramified
