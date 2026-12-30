import Langlands.Endoscopy.GlobalPacket.Exhaustion.DiscreteRange
import Langlands.Endoscopy.GlobalPacket.Exhaustion.BlockModels
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalAssembly
import Langlands.Endoscopy.GlobalPacket.PairData
import Langlands.Endoscopy.GlobalPacket.Decomposition

/-! # Local representations and the prescribed packet at an admissible parameter -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.StandardModel Langlands.Endoscopy.Generic

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet Parameter Parameter.GlobalGL
universe v r w m n q

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {σ : HeckeData.Symmetries F X.G} {N : ℕ}
  {E : Type} [Field E] [NumberField E] [Algebra F E] {c : E ≃+* E}

/-- At a finite place take the original smooth representation, at infinity the Hilbert action. -/
abbrev PlaceModel (X : HeckeStage F) : Place F → Type (w+1)
  | .inl i => LocalAction.{w} (PlaceGroupPoints F X.G (.inl i))
  | .inr p => SmoothModel.{w} (PlaceGroupPoints F X.G (.inr p))

/-- The label is the isomorphism class together with its image by the same
local symmetry that defines the symmetric Hecke algebra. -/
def orbitLabel (X : HeckeStage F) (σ : HeckeData.Symmetries F X.G) :
    ∀ v, PlaceModel.{w} X v → Set (PlaceModel.{w} X v)
  | .inl i, M => {R | ∃ e : M.H ≃ₗᵢ[ℂ] R.H,
      (∀ g x, e (M.ρ g x) = R.ρ g (e x)) ∨ (∀ g x, e (M.ρ g x) = R.ρ (σ (.inl i) g) (e x))}
  | .inr p, M => {R | ∃ e : M.V ≃ₗ[ℂ] R.V,
      (∀ g x, e (M.ρ g x) = R.ρ g (e x)) ∨ (∀ g x, e (M.ρ g x) = R.ρ (σ (.inr p) g) (e x))}

def LocalModels.atPlace {I : Place F → Type r} {U : ∀ v, Set (I v)} {S : Finset (FinitePlace F)}
    (L : LocalModels.{r,w} X S U) : ∀ v, I v → PlaceModel.{w} X v
  | .inl i => L.arch i
  | .inr p => L.fin p

/-- Both infinite and finite split places of the quadratic extension. -/
def Target.Split (T : Target F N E c) : Place F → Prop := by
  cases T with
  | mok d =>
    exact Sum.elim (fun i => ∃ w : NumberField.InfinitePlace _,
      w.comap (algebraMap F _) = i ∧ infinitePlaceEquiv d.conj.toRingEquiv w ≠ w)
      (fun p => ∃ w, d.Split p w)
  | oddSO | sp | evenSO => exact fun _ => False

/-- At a chosen split prime identify the supplied model with the local GL
representation pulled back along the group isomorphism and untwisted by χ. -/
def SplitTransport (X : HeckeStage F) (N : ℕ) (d : Unitary.Datum F E) :
    ∀ i, PlaceModel.{w} X i → Prop
  | .inl i, M => ∃ (a : NumberField.InfinitePlace E)
      (e : PlaceGroupPoints F X.G (.inl i) ≃ₜ* Matrix.GeneralLinearGroup (Fin N) (InfiniteCompletion E a))
      (R : LocalAction.{w} (Matrix.GeneralLinearGroup (Fin N) (InfiniteCompletion E a)))
      (j : M.H ≃ₗᵢ[ℂ] R.H),
      a.comap (algebraMap F E) = i ∧ infinitePlaceEquiv d.conj.toRingEquiv a ≠ a ∧
      ∀ g x, j (M.ρ g x) = ((d.χ.infiniteComponent a (Matrix.GeneralLinearGroup.det (e g)) : ℂ)⁻¹) •
        R.ρ (e g) (j x)
  | .inr p, M => ∃ (a : FinitePlace E)
      (e : PlaceGroupPoints F X.G (.inr p) ≃ₜ* FiniteLocalGL E N a)
      (R : SmoothModel.{w} (FiniteLocalGL E N a)) (j : M.V ≃ₗ[ℂ] R.V), d.Split p a ∧
      ∀ g x, j (M.ρ g x) = ((d.χ.finiteComponent a (Matrix.GeneralLinearGroup.det (e g)) : ℂ)⁻¹) •
        R.ρ (e g) (j x)

def Target.Transport (T : Target F N E c) (X : HeckeStage F) : ∀ i, PlaceModel.{w} X i → Prop := by
  cases T with
  | mok d => exact SplitTransport X N d
  | oddSO | sp | evenSO => exact fun _ _ => False

variable [CompactSpace (AdeleQuotient E)]

/-- The second GL argument in Mok's normalization is the conjugate of the
second cuspidal class, equivalently its dual on the fixed locus. -/
def Target.Right (T : Target F N E c) {k : ℕ+} (y z : FixedClass c k) : Prop := by
  cases T with
  | mok d => exact z.val = y.val.arithmeticComap d.conj.toRingEquiv ∧ z.val.IsContragredientOf y.val
  | oddSO | sp | evenSO => exact z = y

/-- Component presentation and number of copies before character selection. -/
structure ComponentData (s : Blocks c) where
  Γ : Type
  [group : AddCommGroup Γ]
  [finite : Finite Γ]
  j : Γ →+ s.family.Full
  copies : ℕ

attribute [instance] ComponentData.group ComponentData.finite

/-- Use the determinant index itself in even orthogonal type. -/
def Target.components (T : Target F N E c) (s : Blocks c) (hd : degree s.sum = N) :
    ComponentData s := by
  cases T with
  | sp => exact ⟨s.family.Sp, s.family.spMap.toAddMonoidHom, 1⟩
  | evenSO h _ _ _ =>
    have hz : s.family.det (z s.Index) = 0 := by
      rw [s.det_z, hd]
      obtain ⟨k,hk⟩ := h
      rw [hk, Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    exact ⟨s.family.SOEven hz, (s.family.evenMap hz).toAddMonoidHom, s.evenOrbitCount⟩
  | oddSO | mok => exact ⟨s.family.Full, AddMonoidHom.id _, 1⟩

def Target.Legal (T : Target F N E c) (s : Blocks c) (x : Packet.A s.Index) : Prop :=
  T.connected = true → s.family.det x = 0

/-- Actual adjoint determinants on legal representatives. The equivalence and
projection equations identify the component indexing used for their lifts. -/
structure AdjointData (T : Target F N E c) (s : Blocks c) (hd : degree s.sum = N) where
  W : Type m
  [wgroup : Group W]
  P : Type n
  [pgroup : Group P]
  L : MatrixLGroup W
  parameter : ParameterImage L P
  basis : parameter.AdjointBasis
  root : ParameterImage.RootNumbers basis F
  component : Multiplicative (T.components s hd).Γ ≃* parameter.Components
  lift : ∀ x, T.Legal s x → parameter.centralizer
  projects : ∀ x hx, ∃ y, (T.components s hd).j y = s.family.centralRelations.mkQ x ∧
    parameter.proj (lift x hx) = component (Multiplicative.ofAdd y)

attribute [instance] AdjointData.wgroup AdjointData.pgroup

/-- Local input on all occurrences, including those outside the sign cut.
The same smooth models and archimedean actions give the packet labels. -/
structure CountedPacket (X : HeckeStage F) (σ : HeckeData.Symmetries F X.G)
    (T : Target F N E c) (s : Blocks c) (hd : degree s.sum = N) where
  K : Place F → Type v
  [finite : ∀ i, Fintype (K i)]
  D : ∀ i, Localization s (K i)
  paired : T.connected = true → ∀ i, (D i).PairedRemainder
  decomposes : ∀ i, ¬ T.Split i →
    let k : LocalKind := Sum.elim (fun _ => .archimedean) (fun _ => .nonarchimedean) i
    ∃ (W : Type) (_ : Group W) (_ : TopologicalSpace W)
      (f : Components (fixedData c) k W) (d : ConjugationData W)
      (L : Decomposition s f d T.parity (K i)), L.localization = D i
  P : ∀ i, PairedPacket.{w+1,v,r} (Set (PlaceModel.{w} X i)) (D i).family.Full
  U : ∀ i, Set (P i).Occ
  S₀ : Finset (FinitePlace F)
  models : LocalModels.{r,w} X S₀ U
  labels : ∀ i a, (P i).label a = orbitLabel X σ i (models.atPlace i a)
  splitGL : ∀ i, T.Split i → PlaceModel.{w} X i
  untwist : ∀ i h, T.Transport X i (splitGL i h)
  split : ∀ i (h : T.Split i), IsEmpty (K i) ∧ Nonempty (Unique (P i).Occ) ∧
    ∀ a, (P i).label a = orbitLabel X σ i (splitGL i h) ∧ (P i).pairing a = 1
  unique : ∀ p ∉ S₀, ∃! i, i ∈ U (.inr p)
  trivial : ∀ p ∉ S₀, ∀ i ∈ U (.inr p), (P (.inr p)).pairing i = 1
  measure : ∀ i, Measure (PlaceGroupPoints F X.G i)
  haar : ∀ i ∈ slicePlaces S₀, (measure i).IsHaarMeasure
  R : PairFactors s
  signs : R.Signs
  additive : AdditiveData E
  pairs : ∀ i j : s.Index, i ≠ j → ∃ (y : FixedClass c j.val.m)
    (b : PairData.{0,q} additive i.val.label y), T.Right j.val.label y ∧
      ∀ w, R.value w i.val.label j.val.label = b.value (1 / 2) w
  adj : AdjointData.{m,n} T s hd

attribute [instance] CountedPacket.finite

namespace CountedPacket
variable {T : Target F N E c} {s : Blocks c} {hd : degree s.sum = N}
  (B : CountedPacket.{v,r,w,m,n,q} X σ T s hd)

/-- The comparison with the adjoint product is an explicit input. -/
def Compares : Prop := ∀ x hx,
  B.adj.root.value (B.adj.lift x hx) = B.signs.epsilon (s.family.centralRelations.mkQ x)

abbrev Occ := RestrictedOccurrences (P := B.P) B.U

def Cut (π : B.Occ) : Prop := ∀ x hx,
  Localization.pairing B.D π.val (s.family.centralRelations.mkQ x) = B.adj.root.value (B.adj.lift x hx)

def Rows (π : B.Occ) : Prop := if T.outer then ∃ a, RowTest (R := B.R) B.D π.val a
  else RowTest (R := B.R) B.D π.val 0

/-- Canonical local packet before the integrated actions are constructed. -/
def packet : LocalPacket.{v,w+1,r,0,0,w} X where
  L i := (B.D i).family.Full
  Irr i := Set (PlaceModel.{w} X i)
  P := B.P
  U := B.U
  Γ := (T.components s hd).Γ
  finiteGroup := Fintype.ofFinite _
  loc i := (B.D i).full.toAddMonoidHom.comp (T.components s hd).j
  ε := B.signs.epsilon.compAddMonoidHom (T.components s hd).j
  C := Fin (T.components s hd).copies
  S₀ := B.S₀
  models := B.models
  unique := B.unique
  trivial := B.trivial
  measure := B.measure
  haar := B.haar

variable [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]

def block (π : B.packet.Actions σ) : BlockPacket.{v,w+1,r,w} X σ s where
  K := B.K
  D := B.D
  Irr i := Set (PlaceModel.{w} X i)
  P := B.P
  U := B.U
  R := B.R
  h := B.signs
  π := π

abbrev canonical (π : B.packet.Actions σ) :=
  (B.block π).model (T.components s hd).j
    (B.signs.epsilon.compAddMonoidHom (T.components s hd).j) (T.components s hd).copies

/-- Count on the adjoint cut and express it by the row test. -/
def Count (π : B.packet.Actions σ) : Prop :=
  B.packet.model π = B.canonical π ∧
  (B.canonical π).Counts.{v,w+1,r,w,w+1} B.Cut (T.multiplicity s) ∧
  (∀ a, B.Cut a ↔ B.Rows a) ∧ 0 < Fintype.card (B.canonical π).C ∧
  (∀ a, Nontrivial (π a).V) ∧
  (∀ a : B.Occ, ∀ i, a.val.label i = orbitLabel X σ i (B.models.atPlace i (a.val.occ i))) ∧
  ∀ i (h : T.Split i), ∀ a : B.Occ,
    a.val.label i = orbitLabel X σ i (B.splitGL i h) ∧ a.val.localChar i = 1

end CountedPacket

/-- Nonzero adelic space and spherical reference vectors on the same completions. -/
def LocalPacket.Genuine [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (M : LocalPacket.{v,w+1,r,0,0,w} X) (π : M.Actions σ) : Prop :=
  (∀ a, Nontrivial (π a).V) ∧
  ∃ (P : AdmissibleFactors.{r,w} X M.S₀ M.U) (A : SliceFamily X σ M.S₀),
    M.models.Completes P ∧ (∀ i : RestrictedOccurrences (P := M.P) M.U, P.Realizes i.val.occ A (π i)) ∧
    (∀ i a, (P.R i a).unit ≠ 0) ∧ ∀ p ∉ M.S₀, ∀ a ∈ M.U (.inr p),
      (P.R (.inr p) a).unit ∈ (P.R (.inr p) a).fixed (sliceUnits X (.inr p))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
