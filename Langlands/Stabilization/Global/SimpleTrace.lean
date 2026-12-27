import Langlands.Stabilization.Global.SimpleInfinity
import Langlands.Endoscopy.Archimedean.FiniteTypeTransfer
import Langlands.Endoscopy.Archimedean.PaleyWienerTranslation

/-! # Joint archimedean lifting from ordinary and stable trace models -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy.Archimedean
open PW PW.Levi PW.Levi.Characters CompactTransfer

namespace Langlands.Stabilization.Global
namespace SimpleSpectrum

variable {A : Tests.{0,0}} {U : Type} (M : TraceModel.{0,0,0,0,0,0,0,0,0,0,0} A U)

/-- Tag each elliptic basis element by its inducing Levi. -/
abbrev Index := Σ a, (M.C a).Index

def combined : Data (Index M) :=
  letI : Fintype M.Levi := Fintype.ofFinite _
  { dim := fun i => (data M.C i.1).dim i.2
    maxDim := Finset.univ.sup fun a => (data M.C a).maxDim
    dim_le := fun i => ((data M.C i.1).dim_le i.2).trans
      (Finset.le_sup (f := fun a => (data M.C a).maxDim) (Finset.mem_univ i.1))
    size := fun i => (data M.C i.1).size i.2 }

def flatten : Families (data M.C) →ₗ[ℂ] (combined M).Family where
  toFun f i := (data M.C i.1).read (f i.1) i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Weyl transport acts by parameter equivalences in the chosen coordinates. -/
def WeylRows (R : Setoid (combined M).Point) : Prop :=
  ∀ σ p, ∃ q, R.r p q ∧ ∀ f,
    flatten M (M.action σ f) p.1 p.2 = flatten M f q.1 q.2

variable {B : Target.{0,0}} {H V : Type} [Group H] [MulAction H V]
  (N : StableModel.{0,0,0,0,0,0,0,0,0,0,0,0,0} B H V)

/-- A single chart with its original size and spectral variables. -/
def oneChart {J : Type} (Q : Data J) (j : J) : Data Unit where
  dim _ := Q.dim j
  maxDim := Q.maxDim
  dim_le _ := Q.dim_le j
  size _ := Q.size j

/-- The stable coordinates read the entire stable spectrum. Each chart has
a fixed spectral type and its row is a finite sum of ordinary trace rows
after affine changes in the twist. -/
structure StableRows {J : Type} (Q : Data J) where
  param : Q.Point → N.Point
  covers : Function.Surjective param
  kind : J → Orbits H V
  finite : ∀ t, {j | kind j = t}.Finite
  type_eq : ∀ p, N.ν (param p) = kind p.1
  row : ∀ j, (fun (g : B.test) (_ : Unit) z => N.Ψ (B.ker.mkQ g) (param ⟨j,z⟩)) ∈
    Submodule.span ℂ {f : B.test → (oneChart Q j).Family |
      ∃ a, ∃ c : AffineChange (data N.ordinary.C a) (oneChart Q j),
        f = fun g => c.raw ((data N.ordinary.C a).read (N.ordinary.Φ g a))}

variable {N} {J : Type} {Q : Data J}

def StableRows.read (D : StableRows N Q) : B.Stable →ₗ[ℂ] Q.Family where
  toFun s j z := N.Ψ s (D.param ⟨j,z⟩)
  map_add' x y := by funext j z; simp
  map_smul' c x := by funext j z; simp

variable {M} {ι : J → Index M} {X Y R : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Comparison with the joint test spaces. The source includes all finite
compact types. Transfer is given on the indicated inducing parameters. -/
structure TraceComparison (C : Charts (combined M) ι) (D : StableRows N (induced (combined M) ι))
    (O : OrbitalPair X Y R) where
  weyl : WeylRows M C.source
  source : X →ₗ[ℂ] A.test
  contains : ∀ f, (∃ Ω, A.bounded Ω f) → f ∈ LinearMap.range source
  target : Y →ₗ[ℂ] B.test
  compact : ∀ y, ∃ Ω, B.toTests.bounded Ω (target y)
  transfer : A.test →ₗ[ℂ] B.Stable
  spectral : ∀ f j, D.read (transfer f) j = flatten M (M.Φ f) (ι j)
  invariant : ∀ y, Invariant _ C.target (D.read (B.ker.mkQ (target y)))
  rows : B.Stable →ₗ[ℂ] (R → ℂ)
  source_rows : ∀ x, O.transfer x = rows (transfer (source x))
  target_rows : ∀ y, O.stable y = rows (B.ker.mkQ (target y))

end SimpleSpectrum
open SimpleSpectrum

/-- The ordinary Weyl image, compact type comparison and affine stable
rows give the joint simple model and lifting on regular rows. -/
def SimpleTraceStatement : Prop :=
  SimpleInfinityStatement.{0,0,0,0,0,0} →
  ∀ {A : Tests.{0,0}} {U : Type} {M : TraceModel.{0,0,0,0,0,0,0,0,0,0,0} A U}
    {B : Target.{0,0}} {H V : Type} [Group H] [MulAction H V]
    {N : StableModel.{0,0,0,0,0,0,0,0,0,0,0,0,0} B H V}
    {J : Type} {ι : J → Index M} (C : Charts (combined M) ι)
    (D : StableRows N (induced (combined M) ι))
    {X Y R : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (O : OrbitalPair X Y R), TraceComparison C D O → Nonempty (Model C O B.Stable) ∧ O.Lifts

end Langlands.Stabilization.Global
