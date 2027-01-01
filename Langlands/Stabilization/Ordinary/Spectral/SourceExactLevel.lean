import Langlands.Stabilization.Ordinary.Spectral.SourceAuxiliaryLevel
import Langlands.Stabilization.Ordinary.Spectral.SourceFixedSpans

/-! # Refinements at prescribed places and insertion of a single unit -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open scoped Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary CentralFibre

namespace Langlands.Stabilization.Ordinary.Spectral

open DiscreteInduction DiscreteCoverage RealizedLevels RealizedLevels.Discrete
attribute [local instance] sourceSupportedGroup RationalTest.component_affine
  RationalTest.component_finiteType DiscreteCoverage.componentAffineHom

universe w u z r l
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {D : DiscreteSystem.{w} G}
  {L : D.Level} {V : Finset (Place F)}

namespace DiscreteCoverage

/-- The component level obtained by restricting the original outside
compact open to adeles trivial on the enlarged set of places. -/
def componentAt (L : D.Level) (h : L.V ⊆ V) (i : G.Index) : (D.component i).A.Level where
  V := V
  K := outsideLevel (SphericalLevel.finiteUnit (L.levels i)) V
  compact := isCompact_outsideLevel (SphericalLevel.compact_finiteUnit _) (fun w => h (L.arch w))
  isOpen := isOpen_outsideLevel _ _
  unramified z hz := by
    have h₀ : (L.test i).V ⊆ V := (L.places i).symm ▸ h
    have hm : z.val.val ∈ awaySubgroup F (G.component i).G (L.test i).V :=
      (mem_awaySubgroup _ _ _).mpr fun v hv => (mem_awaySubgroup _ _ _).mp z.val.property v (h₀ hv)
    let z₀ : awayCenter (L.test i).V (D.component i).A.Z := ⟨⟨z.val.val, hm⟩, z.property⟩
    apply (L.test i).unramified z₀
    rw [test_outside L i]
    exact hz
  split := DiscreteCoverage.split D i V

/-- Add precisely the places of `V` outside `L.V`, retaining the level
and torus data at every finite place. -/
def levelAt (L : D.Level) (h : L.V ⊆ V) : D.Level :=
  let hm (v : FinitePlace F) (hv : v ∉ V.toRight) : v ∉ L.finite :=
    fun hv' => hv (Finset.mem_toRight.mpr (h ((L.finite_spec v).mp hv')))
  { V := V
    arch := fun w => h (L.arch w)
    finite := V.toRight
    finite_spec := fun _ => Finset.mem_toRight
    test := componentAt L h
    places := fun _ => rfl
    levels := L.levels
    outside := fun i => SphericalLevel.map_outsideLevel (L.levels i) (fun w => h (L.arch w))
    hyperspecial := fun i v hv => L.hyperspecial i v (hm v hv)
    torus := L.torus
    torus_hyperspecial := fun v hv => L.torus_hyperspecial v (hm v hv)
    unramified := fun v hv => L.unramified v (hm v hv) }

theorem refines_levelAt (h : L.V ⊆ V) : Refines L (levelAt L h) := ⟨h, rfl, rfl⟩

end DiscreteCoverage

namespace SourceProducts.TensorLevels

variable {Lv : TransferLevels G} (H : TensorLevels D Lv L.V) (hL : CompatibleLevel Lv L)
  {p : FinitePlace F} (hp : Sum.inr p ∉ L.V)

/-- Adjoin the specified finite place to the original compatible level. -/
def auxiliary : AuxiliaryLevel Lv L L.V :=
  let h : L.V ⊆ insert (Sum.inr p) L.V := Finset.subset_insert _ _
  let M := levelAt L h
  let e := refines_levelAt h
  ⟨M, e, (H.spherical hL e).target, fits D (fitsStatement F G D.Z D.ζ Lv) H.arch M,
    ⟨p, (M.finite_spec p).mpr (Finset.mem_insert_self _ _)⟩, hp, rfl, H.good p hp⟩

@[simp] theorem auxiliary_place : (H.auxiliary hL hp).aux.val = p := rfl

@[simp] theorem auxiliary_places : (H.auxiliary hL hp).M.V = insert (Sum.inr p) L.V := rfl

/-- Any system of local factors as in `AuxiliaryLevel.Factors` works
simultaneously for every original projected test at this added place. -/
theorem auxiliary_mem (Y : (H.auxiliary hL hp).Factors.{w,r,l}) (f : L.Tests) :
    (H.auxiliary hL hp).refines.enlarge f ∈
      Submodule.span ℂ (Set.range (Y.maps.product (H.auxiliary hL hp).fit)) :=
  H.enlarge_mem hL _ _ Y.covers f

end SourceProducts.TensorLevels

namespace SourceProducts.AuxiliaryLevel.Factors

variable {ι : Type u} {A : Diagram.{w,u} F ι} {P : A.Parameters.{w,u,z}} {i : ι}
  {L : (A.site i).data.Level} {X : AuxiliaryLevel (A.site i).levels L V}
  {ν : P.Ω i} {t : ℝ}

/-- Local identifications and the kernel condition at the auxiliary place
provide the underlying maps and their coverage for tensor descent. -/
def refinement (Y : X.Factors.{w,r,l})
    (h : P.ProductDescent Y.A (Y.maps.product X.fit) ν t) :
    P.TensorRefinement.{w,u,z,r,l} L V ν t :=
  ⟨X.M, X.refines, X.subset, X.compat, X.fit, Y.A, Y.maps, Y.covers, h⟩

end SourceProducts.AuxiliaryLevel.Factors
end Langlands.Stabilization.Ordinary.Spectral
