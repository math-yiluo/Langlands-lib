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

/-- The target has one local label. Its component is the localization of
any global auxiliary component, since the global index is a subsingleton. -/
def target : Coordinates T.target T.aux.H where
  label _ _ := ()
  loc v i := by
    have hi : i = T.aux.index := T.aux.subsingleton_index.elim _ _
    subst i
    exact (T.aux.H.localization v).component T.aux.index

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
end Coordinates
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
