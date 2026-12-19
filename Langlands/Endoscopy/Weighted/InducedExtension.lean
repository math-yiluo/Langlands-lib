import Langlands.Endoscopy.Weighted.CentralTorusShifts
import Langlands.Endoscopy.Weighted.InducedRegular
import Langlands.Endoscopy.Weighted.OrbitalSupport
import Langlands.Endoscopy.Weighted.SemisimpleExtension

/-! # From regular scalar sums to distributions of finite orbital support -/

noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r e l s k

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {P : InducedRegular.{u,v,w,t,e,l} F}

/-- Class maps on the same regular indices as the matching diagrams and
quotient presentations on ordinary and stable test functions. -/
structure InducedClasses (P : InducedRegular.{u,v,w,t,e,l} F) where
  Y : Type s
  C : Type s
  [topY : TopologicalSpace Y]
  [topC : TopologicalSpace C]
  [t2Y : T2Space Y]
  [t2C : T2Space C]
  [lcY : LocallyCompactSpace Y]
  [lcC : LocallyCompactSpace C]
  [tdY : TotallyDisconnectedSpace Y]
  [tdC : TotallyDisconnectedSpace C]
  [topIndex : TopologicalSpace P.B.Index]
  p : P.A.Index → Y
  q : P.B.Index → C
  d : C → Y
  ordinary : OrbitalSpace P.A p
  stable : OrbitalSpace P.B q
  q_cont : Continuous q
  d_cont : Continuous d
  eval_cont : ∀ f : P.B.Q, Continuous fun j => P.B.eval j f
  dense : Dense P.L.ambient
  diagrams : ∀ j : P.L.allRows.regular, ∀ i b,
    P.L.U.diagram b (P.L.q j.val) (P.L.p i) → p i = d (q j.val)
  K : Type k
  [field : Field K]
  [zero : CharZero K]
  emb : F →+* K
  G : GroupScheme (Spec (CommRingCat.of K))
  [affine : IsAffineHom G.X.hom]
  [finite : LocallyOfFiniteType G.X.hom]
  M : SubgroupFunctor G
  closed : M.IsClosedRepresentable
  y : C → (G ≅ G)

attribute [instance] InducedClasses.topY InducedClasses.topC InducedClasses.t2Y InducedClasses.t2C
  InducedClasses.lcY InducedClasses.lcC InducedClasses.tdY InducedClasses.tdC InducedClasses.field
  InducedClasses.zero InducedClasses.affine InducedClasses.finite

namespace InducedClasses
variable (H : InducedClasses.{u,v,w,t,e,l,s,k} P)

/-- Local ordinary expansion, including its compatibility with the auxiliary
lifts. No finite-dimensionality is required here. -/
def Germs : Prop :=
  ∀ c, Equisingular H.M (H.y c) →
    ∃ V : LocalComparison P.A (distributionTower P.tower P.aux),
      V.Expands P.R (classFilter H.p (H.d c)) (classFilter H.q c) P.L.ambient ∧
      V.Vanishes (classFilter H.p (H.d c))

/-- Restrict the full matching only for the regular comparison. -/
def toClassData (h : P.Comparison) (m : MatchedInvariants P.L.allRows H.p H.q H.d) :
    ClassData.{u,v,w,t,s,k} (P.toRegular h) where
  C := H.C
  Y := H.Y
  topIndex := H.topIndex
  p := H.p
  q := H.q
  d := H.d
  q_cont := H.q_cont
  d_cont := H.d_cont
  eval_cont := H.eval_cont
  dense := H.dense
  levi := P.L.allRows
  restricts := fun j => ⟨P.L.sub j.property, rfl⟩
  transfer := P.L.transfer
  matched := m
  K := H.K
  emb := H.emb
  G := H.G
  M := H.M
  closed := H.closed
  y := H.y

end InducedClasses

/-- Central shifts in points, characters, diagrams and the geometric group.
The last three fields concern the ordinary weighted descent and auxiliary lifts. -/
structure InducedShifts (H : InducedClasses.{u,v,w,t,e,l,s,k} P) where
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
  W : WeightedDescent P.A S
  ordinary : W.Realizes P.R (fun x => (a x).onDist) coordinateRadius
  covers : ∀ γ, H.ordinary.OnFiniteOrbits γ → γ ∈ W.space
  auxiliary : ∀ δ, H.stable.OnFiniteOrbits δ → ∀ n,
    (P.aux n).ShiftData S' coordinateRadius (fun x => (b x).onDist) δ

attribute [instance] InducedShifts.finiteI InducedShifts.finiteJ

/-- The pointwise hypotheses yield matched classes, root pullback data,
translation of the full rows and the geometric shifts. -/
def InducedTransportStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F], 5 < residueChar F →
    ∀ (P : InducedRegular.{u,v,w,t,e,l} F) (H : InducedClasses.{u,v,w,t,e,l,s,k} P)
      (U : InducedShifts H),
      MatchedInvariants P.L.allRows H.p H.q H.d ∧
      SmallRootCoordinates U.S ∧ TwistRoots F U.S U.S' U.D ∧
      (∀ᶠ x in 𝓝 1, TranslatedRows P.L.allRows (U.a x) (U.b (torusMap U.D x)) 1) ∧
      GeometricShifts U.S U.D P.L.T (classFilter H.q) (fun c => Equisingular H.M (H.y c))
        (fun x => (U.a x).onDist) (fun x => (U.b x).onDist)

/-- The scalar identity on the original ambient-regular rows implies both
finite orbital support of the transfer and equality of the two weighted forms. -/
def InducedIdentityStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F], 5 < residueChar F →
    ∀ (ι : Type r) (p : ι → InducedRegular.{u,v,w,t,e,l} F),
      RegularSupportIdentity (fun i => (p i).L.rows.regular)
        (fun i j => ((p i).sums j).endoscopic) (fun i j => ((p i).sums j).transferred) →
      ∀ i (H : InducedClasses.{u,v,w,t,e,l,s,k} (p i)), H.Germs → ∀ _ : InducedShifts H,
        ∀ δ, H.stable.OnFiniteOrbits δ → H.ordinary.OnFiniteOrbits ((p i).L.T.dualMap δ) ∧
          (distributionTower (p i).tower (p i).aux).rE (p i).root (p i).D.coefficient δ =
            (p i).R.r ((p i).L.T.dualMap δ)

def InducedExtensionStatement : Prop :=
  InducedTransportStatement.{u,v,w,t,e,l,s,k} ∧ InducedIdentityStatement.{u,v,w,t,r,e,l,s,k}

end Langlands.Endoscopy.Weighted.Unramified
