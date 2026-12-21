import Langlands.Endoscopy.Weighted.AuxiliaryRows
import Langlands.Endoscopy.Weighted.DeformationGerms
import Langlands.Endoscopy.Weighted.OrbitValues

/-! # The distribution identity from twisted unit orbital integrals -/

noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm
open MeasureTheory Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r e l s k m x y z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Local hypotheses on actual point integrals at an equisingular class. -/
def LeviSlices.UnitData {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
    {R : Ordinary A} {O : OrbitalSpace A p} (D : LeviSlices.{u,v,s,e} R O)
    (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (c : Y) : Prop :=
  T2Space R.G ∧ LocallyCompactSpace R.G ∧ IsClosed (D.M : Set R.G) ∧
  SFinite D.dm ∧ SFinite D.ν ∧
  (∃ U ∈ 𝓝 c, IsProperMap (fun z : D.incidence U => z.val.1)) ∧
  ∃ Δ : Y → F, ContinuousAt Δ c ∧ Δ c ≠ 0 ∧ ∀ᶠ y in 𝓝 c,
    D.ratio y = (Real.sqrt (residueNormalizedAbsoluteValue F (Δ y)) : ℂ) ∧
    D.PointFormulas.{u,v,s,t,l,e} F Δ y

/-- Common input for the original ordinary form and each auxiliary ordinary form. -/
def UnitDescent {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
    {I : Type} [Fintype I] (R : Ordinary A) (O : OrbitalSpace A p)
    (S : Finset (I → ℤ)) (a : Torus F I → OrbitalTranslation A) : Prop :=
  (∀ g, ‖(O.ω g : ℂ)‖ = 1) ∧
  ∃ (W : WeightedDescent A S) (_ : SemilatticeSup W.diagram.Ambient)
    (_ : OrderBot W.diagram.Ambient) (_ : Fintype W.diagram.Ambient) (T : W.FlatData.{u,v,e}),
    W.form W.top = R ∧ T.UnitOrbits.{u,v,t,s,e,m,x,y,z} (fun r => (a r).onDist) ∧
    ∀ c, O.HasValues c W.generators

/-- The same matching is used to lift equisingular classes and moving distributions. -/
def AuxiliaryRows.UnitMotion {B : Tests.{u,v}} {C : Type s} [TopologicalSpace C]
    {D : Auxiliary B} {q : B.Index → C} {V : Set B.Index} {J : Type} [Fintype J]
    (R : AuxiliaryRows D q V) (S : Finset (J → ℤ)) (b : Torus F J → OrbitalTranslation B) : Prop :=
  ∃ a : Torus F J → OrbitalTranslation D.aux,
    (∀ᶠ t in 𝓝 1, TranslatedRows R.m (a t) (b t) 1) ∧
    (∀ h, ∀ᶠ t in 𝓝 1, Function.Commute (R.z h).test (a t).test) ∧
    UnitDescent.{u,v,t,e,s,m,x,y,z} D.ordinary R.O S a

variable {P : InducedRegular.{u,v,w,t,e,l} F}

/-- Pointwise central transport, equisingular slices and the two unit deformations. -/
structure UnitShifts (H : InducedClasses.{u,v,w,t,e,l,s,k} P) where
  I : Type
  J : Type
  [finiteI : Fintype I]
  [finiteJ : Fintype J]
  S : Finset (I → ℤ)
  S' : Finset (J → ℤ)
  D : J → I → ℤ
  restricted : RestrictedCharacters S S' D
  card : Fintype.card restricted.B ≤ P.dim
  a : Torus F I → OrbitalTranslation P.A
  b : Torus F J → OrbitalTranslation P.B
  z : Torus F I →* P.M
  z' : Torus F I →* P.L.M'
  cont : Continuous z
  cont' : Continuous z'
  central : ∀ x, z x ∈ Subgroup.center P.M
  diagrams : ∀ x d δ γ, P.L.U.diagram d (P.L.Q.left (z' x) δ) (P.L.P.left (z x) γ) ↔
    P.L.U.diagram d δ γ
  source : ∀ x i, ∃ g, P.L.p ((a x).index i) = P.L.P.conj g (P.L.P.left (z x) (P.L.p i)) ∧
    (a x).factor i = P.L.ω g
  target : ∀ x (j : P.L.allRows.regular),
    (b (torusMap D x)).index j.val ∈ P.L.allRows.regular ∧
    P.L.q ((b (torusMap D x)).index j.val) = P.L.Q.left (z' x) (P.L.q j.val) ∧
    (b (torusMap D x)).factor j.val = 1
  σ : Torus F J → H.C → H.C
  continuous : ∀ x, Continuous (σ x)
  classes : ∀ x j, H.q ((b x).index j) = σ x (H.q j)
  inner : Torus F I → (H.G ≅ H.G)
  geometricAction : CentralTorusShifts H.emb H.M H.y inner S (fun x => σ (torusMap D x))
  at_one : ∀ c, Tendsto (fun r => σ r c) (𝓝 1) (𝓝 c)
  descent : UnitDescent.{u,v,t,e,s,m,x,y,z} P.R H.ordinary S a
  rows : ∀ n, AuxiliaryRows (P.aux n) H.q P.L.ambient
  motion : ∀ n, (rows n).UnitMotion.{u,v,t,e,s,m,x,y,z} S' b
  slices : ∀ c, Equisingular H.M (H.y c) →
    (∃ D : LeviSlices.{u,v,s,e} P.R H.ordinary, D.M = P.M ∧ D.UnitData.{u,v,t,e,l,s} F (H.d c)) ∧
    ∀ n, ∃ D : LeviSlices.{u,v,s,e} (P.aux n).ordinary (rows n).O,
      ∀ h, D.UnitData.{u,v,t,e,l,s} F ((rows n).action h ((rows n).d c))

/-- The ambient-regular identity implies equality on stable geometric distributions,
with preservation of finite orbital support under transfer. -/
def UnitExtensionStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F], 5 < residueChar F →
    ∀ (ι : Type r) (p : ι → InducedRegular.{u,v,w,t,e,l} F),
      RegularSupportIdentity (fun i => (p i).L.rows.regular)
        (fun i j => ((p i).sums j).endoscopic) (fun i j => ((p i).sums j).transferred) →
      ∀ i (H : InducedClasses.{u,v,w,t,e,l,s,k} (p i)),
      ∀ _ : UnitShifts.{u,v,w,t,e,l,s,k,m,x,y,z} H,
        ∀ δ, H.stable.OnFiniteOrbits δ → H.ordinary.OnFiniteOrbits ((p i).L.T.dualMap δ) ∧
          (distributionTower (p i).tower (p i).aux).rE (p i).root (p i).D.coefficient δ =
            (p i).R.r ((p i).L.T.dualMap δ)

end Langlands.Endoscopy.Weighted.Unramified
