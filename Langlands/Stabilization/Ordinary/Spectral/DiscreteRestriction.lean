import Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete
import Langlands.Endoscopy.Global.TransferSetup

/-! Restriction of transfer tensors to the ordinary discrete test domains. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global Langlands.FiniteTensor
open Langlands.TraceFormula.Ordinary CentralFibre Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {B : PlaceTests F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

/-- Local labels and the base change identifications used for evaluation. -/
structure Coordinates (B : PlaceTests F) (G : GlobalKGroup F) where
  label : ∀ v, G.Index → (B v).I
  loc : ∀ v i, ComponentLocalization (G.component i) ((B v).C (label v i))

namespace Coordinates

variable {S : Setting F} {d : S.Datum} {Z : GlobalCentralTorus S.G}
  {R : Realization d} {ζ : Z.Character} (T : TransferSetup R ζ)

/-- Evaluate on the tuple of local labels of a global component. -/
def source : Coordinates T.source S.G where
  label v := (S.G.localization v).index
  loc v := (S.G.localization v).component

/-- Coordinates at just one global component and its localizations. -/
structure Target (B : PlaceTests F) (G : GlobalKGroup F) where
  index : G.Index
  label : ∀ v, (B v).I
  loc : ∀ v, ComponentLocalization (G.component index) ((B v).C (label v))

/-- The only target label at each place corresponds to the designated component. -/
def target : Target T.target T.aux.H where
  index := T.aux.index
  label _ := ()
  loc v := (T.aux.H.localization v).component T.aux.index

variable (C : Coordinates B G) (i : G.Index) (x : AdelicGroupPoints F (G.component i).G)

/-- Evaluate the entire infinite test at one tuple of points. -/
def joint : B.infinite.Test →ₗ[ℂ] ℂ where
  toFun f := (f (fun v => C.label (.inl v) i)).val
    (fun v => (C.loc (.inl v) i).atPlace x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def block : ∀ b : Block F, B.Local b →ₗ[ℂ] ℂ
  | none => C.joint i x
  | some p => (B (.inr p)).eval (C.label (.inr p) i) ((C.loc (.inr p) i).atPlace x)

/-- Tensor evaluation on a global component at a finite set of places. -/
def eval (V : Finset (Place F)) : B.At V →ₗ[ℂ] ℂ :=
  productFunctional (fun b : ↥(blocks V) => C.block i x b.val)

theorem eval_tprod (V : Finset (Place F)) (f : ∀ b : ↥(blocks V), B.Local b.val) :
    C.eval i x V (PiTensorProduct.tprod ℂ f) =
      ∏ b : ↥(blocks V), C.block i x b.val (f b) :=
  productFunctional_tprod (fun b : ↥(blocks V) => C.block i x b.val) f

variable {D : DiscreteSystem.{w} G} (L : D.Level) (V : Finset (Place F))

/-- The local height-domain function, using the adelic point with identity
coordinates outside the level. -/
def restrict (j : G.Index) :
    B.At V →ₗ[ℂ] (localDomain (L.test j).V (D.component j).A.Z → ℂ) :=
  LinearMap.pi fun y => C.eval j (ofPlaces F (G.component j).G (L.test j).V y.val) V

/-- The local regularity and global projection obligations for a given level. -/
structure Fits : Prop where
  places : L.V = V
  mem : ∀ j f, C.restrict L V j f ∈ (L.test j).space

variable {C L V}

/-- It suffices to realize the prescribed functions on elementary tensors. -/
theorem fits_of_tprod (hv : L.V = V)
    (hm : ∀ j (f : ∀ b : ↥(blocks V), B.Local b.val),
      C.restrict L V j (PiTensorProduct.tprod ℂ f) ∈ (L.test j).space) :
    C.Fits L V := by
  refine ⟨hv, fun j f => ?_⟩
  induction f using PiTensorProduct.induction_on with
  | smul_tprod c v => rw [map_smul]; exact Submodule.smul_mem _ _ (hm j v)
  | add _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg

namespace Fits

variable (h : C.Fits L V)

def atLevel (h : C.Fits L V) : B.At V →ₗ[ℂ] L.Tests :=
  LinearMap.pi fun j => (C.restrict L V j).codRestrict _ (h.mem j)

def adelic (h : C.Fits L V) : B.At V →ₗ[ℂ] AdelicDiscrete.Tests D :=
  (AdelicDiscrete.extend L).comp h.atLevel

theorem atLevel_apply (f : B.At V) (j : G.Index)
    (y : localDomain (L.test j).V (D.component j).A.Z) :
    (h.atLevel f j).val y = C.eval j (ofPlaces F (G.component j).G (L.test j).V y.val) V f := rfl

theorem adelic_apply (f : B.At V) (j : G.Index) :
    h.adelic f j = (L.test j).adelic (h.atLevel f j) := rfl

/-- Every realization with the pointwise tensor formula agrees with the restriction. -/
theorem unique (r : B.At V →ₗ[ℂ] L.Tests)
    (hr : ∀ f j y, (r f j).val y = C.eval j (ofPlaces F (G.component j).G (L.test j).V y.val) V f) :
    r = h.atLevel := by
  apply LinearMap.ext
  intro f
  exact funext fun j => Subtype.ext (funext (hr f j))

end Fits
namespace Target

variable (U : Target B G) (x : AdelicGroupPoints F (G.component U.index).G)

def joint : B.infinite.Test →ₗ[ℂ] ℂ where
  toFun f := (f (fun v => U.label (.inl v))).val (fun v => (U.loc (.inl v)).atPlace x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def block : ∀ b : Block F, B.Local b →ₗ[ℂ] ℂ
  | none => U.joint x
  | some p => (B (.inr p)).eval (U.label (.inr p)) ((U.loc (.inr p)).atPlace x)

variable (L : D.Level) (V : Finset (Place F))

/-- Tensor evaluation restricted to the designated height domain. -/
def restrict : B.At V →ₗ[ℂ] (localDomain (L.test U.index).V (D.component U.index).A.Z → ℂ) :=
  LinearMap.pi fun y => productFunctional (fun b : ↥(blocks V) =>
    U.block (ofPlaces F (G.component U.index).G (L.test U.index).V y.val) b.val)

theorem restrict_tprod (f : ∀ b : ↥(blocks V), B.Local b.val)
    (y : localDomain (L.test U.index).V (D.component U.index).A.Z) :
    U.restrict L V (PiTensorProduct.tprod ℂ f) y = ∏ b : ↥(blocks V),
      U.block (ofPlaces F (G.component U.index).G (L.test U.index).V y.val) b.val (f b) :=
  productFunctional_tprod _ f

structure Fits : Prop where
  places : L.V = V
  mem : ∀ f, U.restrict L V f ∈ (L.test U.index).space

namespace Fits

variable {U L V} (h : U.Fits L V)

/-- The actual target test. Only the designated component enters its definition. -/
def component (h : U.Fits L V) : B.At V →ₗ[ℂ] (L.test U.index).space :=
  (U.restrict L V).codRestrict _ h.mem

/-- Include the designated summand when a distribution is defined on the whole family. -/
def atLevel (h : U.Fits L V) : B.At V →ₗ[ℂ] L.Tests :=
  (LinearMap.single ℂ (fun j => ↥(L.test j).space) U.index).comp h.component

theorem atLevel_index (f : B.At V) : h.atLevel f U.index = h.component f := by
  simp [atLevel]

theorem atLevel_other (f : B.At V) (j : G.Index) (hj : j ≠ U.index) : h.atLevel f j = 0 := by
  simp [atLevel, hj]

def adelic (h : U.Fits L V) : B.At V →ₗ[ℂ] AdelicDiscrete.Tests D :=
  (AdelicDiscrete.extend L).comp h.atLevel

theorem adelic_other (f : B.At V) (j : G.Index) (hj : j ≠ U.index) : h.adelic f j = 0 := by
  change (L.test j).adelic (h.atLevel f j) = 0
  rw [h.atLevel_other f j hj, map_zero]

end Fits
end Target
end Coordinates
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
