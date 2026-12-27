import Langlands.Endoscopy.Weighted.RationalMotion
import Langlands.Endoscopy.Weighted.AuxiliaryClassRows
import Langlands.Endoscopy.Weighted.CentralDiagrams
import Langlands.Endoscopy.Weighted.UnitExtensionProof
import Langlands.Endoscopy.Weighted.UnitSpecializationProof

/-! # From central translations on points to the two unit deformations -/

noncomputable section
open Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField Langlands.LocalField
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.Weighted.OrbitalGerm
namespace Langlands.Endoscopy.Weighted.Unramified
open OrbitalTranslation

universe u v w t r e l s k m x y z d
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I J : Type} [Fintype I] [Fintype J]

section Descent
variable {A : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {p : A.Index → C}
  {G X : Type u} [Group G] {P : TwistedSpace G X} {Z : Torus F I →* G}
  {R : Ordinary A} {O : OrbitalSpace A p} {S : Finset (I → ℤ)} {c : Chart A X}

/-- A single ordinary calculation suffices, with any indexing that induces
pullback by the prescribed point action on tests. -/
def ChartDescent (R : Ordinary A) (O : OrbitalSpace A p) (S : Finset (I → ℤ))
    (c : Chart A X) (P : TwistedSpace G X) (Z : Torus F I →* G) : Prop :=
  ∃ a : Torus F I → OrbitalTranslation A,
    (∀ t f, c.fn ((a t).test f) = c.fn f ∘ P.left (Z t)) ∧
    UnitDescent.{u,v,t,e,s,m,x,y,z} R O S a

theorem ChartDescent.apply (h : ChartDescent.{u,v,t,e,s,m,x,y,z} R O S c P Z)
    (a : Torus F I → OrbitalTranslation A)
    (ha : ∀ t f, c.fn ((a t).test f) = c.fn f ∘ P.left (Z t)) :
    UnitDescent.{u,v,t,e,s,m,x,y,z} R O S a := by
  obtain ⟨b, hb, hu, W, hs, ho, hf, T, hR, ht, hg⟩ := h
  have he : (fun t => (a t).onDist) = fun t => (b t).onDist := by
    funext t
    apply congrArg LinearMap.dualMap
    apply LinearMap.ext
    intro f
    obtain ⟨g, rfl⟩ := A.kernel.mkQ_surjective f
    exact congrArg A.classOf (c.inj ((ha t g).trans (hb t g).symm))
  exact ⟨hu, W, hs, ho, hf, T, hR, he.symm ▸ ht, hg⟩

end Descent

variable {B : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {q : B.Index → C}
  {V : Set B.Index} {D : Auxiliary B}

/-- A point realization of the lift at a single node of the stable recursion. -/
structure AuxiliaryRows.ClassLift (R : AuxiliaryRows D q V) (σ : Torus F J → C → C) where
  G : Type u
  [group : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  [sc : SecondCountableTopology G]
  [lc : LocallyCompactSpace G]
  dg : Measure G
  [haar : dg.IsHaarMeasure]
  X : Type u
  [topX : TopologicalSpace X]
  P : TwistedSpace G X
  H : Type k
  Y : Type k
  [grp : Group H]
  Q : TwistedSpace H Y
  ι : X → Y
  E : StableProjection Q ι R.Y
  M : CentralMotion E P (Torus F J)
  p : D.aux.Index → X
  A : Rational D.aux P dg 1 p
  orbits : R.ClassOrbits M A
  sectionData : R.ClassSection M σ

namespace AuxiliaryRows.ClassLift
attribute [local instance] group top tg meas borel sc lc haar topX grp
variable {R : AuxiliaryRows D q V} {σ : Torus F J → C → C}
  (L : R.ClassLift.{u,v,t,s,k} σ)

/-- Keep the ordinary descent calculation independent of the choice of stable translation. -/
def Descent (S : Finset (J → ℤ)) : Prop :=
  ChartDescent.{u,v,t,e,s,m,x,y,z} D.ordinary R.O S L.A.chart L.P L.M.z

theorem motion {S : Finset (J → ℤ)} {b : Torus F J → OrbitalTranslation B}
    (hb : ∀ t j, q ((b t).index j) = σ t (q j) ∧ (b t).factor j = 1)
    (h : L.Descent.{u,v,t,e,s,k,m,x,y,z} S) : R.UnitMotion.{u,v,t,e,s,m,x,y,z} S b := by
  apply L.orbits.unitMotion L.sectionData hb
  intro a U hz _ hc
  apply ChartDescent.apply h a
  intro t f
  rw [← hc, U.pull, hz]

end AuxiliaryRows.ClassLift

variable {P : InducedRegular.{u,v,w,t,e,l} F} {H : InducedClasses.{u,v,w,t,e,l,s,k} P}
  [TopologicalSpace P.L.X] [TopologicalSpace P.L.X']
  [IsTopologicalGroup P.L.M'] [MeasurableSpace P.L.M'] [BorelSpace P.L.M']

/-- Point realizations of the two centers, the regular matching and the
auxiliary lifts. The ordinary integral calculations are separate. -/
structure OrbitalShifts (H : InducedClasses.{u,v,w,t,e,l,s,k} P) (I J : Type)
    [Fintype I] [Fintype J] where
  S : Finset (I → ℤ)
  S' : Finset (J → ℤ)
  D : J → I → ℤ
  restricted : RestrictedCharacters S S' D
  card : Fintype.card restricted.B ≤ P.dim
  dg : Measure P.M
  dh : Measure P.L.M'
  [haar : dg.IsHaarMeasure]
  [haar' : dh.IsHaarMeasure]
  Z : Torus F I →* P.M
  A : Rational P.A P.L.P dg P.L.ω P.L.p
  labels : A.LabelSpace H.p Z
  B : Stable.{u,v,u,u,d} P.B P.L.Q dh P.L.q
  G : Type k
  X : Type k
  [group : Group G]
  Q : TwistedSpace G X
  ι : P.L.X' → X
  E : StableProjection Q ι H.C
  M : CentralMotion E P.L.Q (Torus F J)
  presentation : CentralMotion.Presentation E B H.q
  preserved : ∀ t, B.chart.Preserved P.L.Q (M.z t)
  transport : ∀ t i j, P.L.Q.left (M.z t) (P.L.q i) = P.L.q j → ∀ a b,
    P.L.Q.IsConjugate ⊤ (P.L.Q.left (M.z t) (B.rep i a)) (B.rep j b) →
      ∃ g, (B.orbit i a).Transport (B.orbit j b) (M.z t) g
  source : GroupScheme (Spec (CommRingCat.of H.K))
  target : GroupScheme (Spec (CommRingCat.of H.K))
  θ : source ≅ source
  θ' : target ≅ target
  atlas : DiagramAtlas.{k,u,v,d} P.L θ θ'
  compatible : ∀ r, atlas.Compatible (Z r) (M.z (torusMap D r))
  inner : Torus F I → (H.G ≅ H.G)
  geometricAction : CentralTorusShifts H.emb H.M H.y inner S (fun r => M.σ (torusMap D r))
  rows : ∀ n, AuxiliaryRows (P.aux n) H.q P.L.ambient
  lift : ∀ n, AuxiliaryRows.ClassLift.{u,v,t,s,k} (rows n) M.σ
  slices : ∀ c, Equisingular H.M (H.y c) →
    (∃ D : LeviSlices.{u,v,s,e} P.R H.ordinary, D.M = P.M ∧ D.UnitData.{u,v,t,e,l,s} F (H.d c)) ∧
    ∀ n, ∃ D : LeviSlices.{u,v,s,e} (P.aux n).ordinary (rows n).O,
      ∀ h, D.UnitData.{u,v,t,e,l,s} F ((rows n).action h ((rows n).d c))

namespace OrbitalShifts
attribute [local instance] group haar haar'
variable [SecondCountableTopology P.L.M'] [LocallyCompactSpace P.L.M']
  (W : OrbitalShifts.{u,v,w,t,e,l,s,k,d} H I J)

theorem unitShifts
    (ha : ChartDescent.{u,v,t,e,s,m,x,y,z} P.R H.ordinary W.S W.A.chart P.L.P W.Z)
    (hl : ∀ n, (W.lift n).Descent.{u,v,t,e,s,k,m,x,y,z} W.S') :
    Nonempty (UnitShifts.{u,v,w,t,e,l,s,k,m,x,y,z} H) := by
  let _ := P.top.t2
  let _ := P.top.lc
  let _ := P.top.sc
  have hM : IsClosed (P.M : Set P.R.G) := by
    rw [P.levi]
    exact Set.isClosed_centralizer _
  let _ : LocallyCompactSpace P.M := hM.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : SecondCountableTopology P.M :=
    hM.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨a, U, hz, _, hc, src⟩ := W.labels.translations
  obtain ⟨b, _, tgt, cls⟩ := W.M.translations W.B W.presentation W.preserved W.transport
  have hc' : Continuous (torusMap (F := F) W.D) := continuous_pi fun j => continuous_eval (W.D j)
  refine ⟨⟨I, J, W.S, W.S', W.D, W.restricted, W.card, a, b,
    W.Z, W.M.z.comp (torusMap W.D), W.labels.cont, W.M.cont.comp hc', W.labels.central,
    fun r => W.atlas.diagrams (W.compatible r), src,
    fun r => W.atlas.target (W.compatible r) _ (tgt _), W.M.σ, W.M.continuous, cls,
    W.inner, W.geometricAction, W.M.tendsto, ha.apply a ?_, W.rows,
    fun n => (W.lift n).motion (fun r j => ⟨cls r j, (tgt r j).2⟩) (hl n), W.slices⟩⟩
  intro t f
  rw [← hc, U.pull, hz]

theorem compare [CharZero F] (hp : 5 < residueChar F)
    {ι : Type r} (p : ι → InducedRegular.{u,v,w,t,e,l} F)
    (hreg : RegularSupportIdentity (fun i => (p i).L.rows.regular)
      (fun i j => ((p i).sums j).endoscopic) (fun i j => ((p i).sums j).transferred))
    (i : ι) {H : InducedClasses.{u,v,w,t,e,l,s,k} (p i)}
    [TopologicalSpace (p i).L.X] [TopologicalSpace (p i).L.X']
    [IsTopologicalGroup (p i).L.M'] [MeasurableSpace (p i).L.M'] [BorelSpace (p i).L.M']
    [SecondCountableTopology (p i).L.M'] [LocallyCompactSpace (p i).L.M']
    (V : OrbitalShifts.{u,v,w,t,e,l,s,k,d} H I J)
    (ha : ChartDescent.{u,v,t,e,s,m,x,y,z} (p i).R H.ordinary V.S V.A.chart (p i).L.P V.Z)
    (hl : ∀ n, (V.lift n).Descent.{u,v,t,e,s,k,m,x,y,z} V.S') :
    ∀ δ, H.stable.OnFiniteOrbits δ → H.ordinary.OnFiniteOrbits ((p i).L.T.dualMap δ) ∧
      (distributionTower (p i).tower (p i).aux).rE (p i).root (p i).D.coefficient δ =
        (p i).R.r ((p i).L.T.dualMap δ) := by
  obtain ⟨U⟩ := V.unitShifts ha hl
  exact unitExtension.{u,v,w,t,r,e,l,s,k,m,x,y,z} F hp ι p hreg i H U

end OrbitalShifts
end Langlands.Endoscopy.Weighted.Unramified
