import Langlands.Representation.CuspidalInduction.SelectHistory
import Langlands.Representation.CuspidalSupport.RationalCenterAlmostFG
import Langlands.Representation.CuspidalSupport.RationalNormKernelCentralFiniteIndex

/-! A single assignment defined without a choice of carrier or new
selection of a compact type. Uniqueness below compares only actual outputs
of this construction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Covering.KaplanSzpruch Cover
attribute [local instance] RootMotion.affineSource RootMotion.pointTopology
universe k u v t w z
variable {κ : Type k} [Field κ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type v} [Group E] [TopologicalSpace E] {q : E →* rationalPoints G}

open RootMotion RootMotion.Actual
variable {D : ParahoricBuildingData G} (h : ChartData D)

theorem center_fg (hG : IsConnectedReductive G) :
    ZCompact.AlmostFG (Subgroup.center (rationalPoints G)) :=
  CuspidalSupport.GeneralCoefficients.rationalCenterAlmostFG F G hG

theorem center_index (hG : IsConnectedReductive G) :
    (Plancherel.rationalCommonNormKernel G ⊔ Subgroup.center (rationalPoints G)).FiniteIndex :=
  CuspidalSupport.rationalCommonNormKernel_sup_center_finiteIndex F G hG

variable [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E] (ext : Extension q)

def commonOrbit (A : SmoothRep κ E) : Set (D.ReducedBuilding × Submodule κ A) :=
  {p | ∃ O, Constructed h ext A O ∧ p ∈ O}

variable {h ext} {A : SmoothRep κ E} {O R : Set (D.ReducedBuilding × Submodule κ A)}

theorem Constructed.eq (a : Constructed h ext A O) (b : Constructed h ext A R) :
    O = R := by
  let e : CompactEquiv A.representation A.representation := ⟨LinearEquiv.refl _ _,fun _ _ _ _ _ => rfl⟩
  have t := a.compact b e
  change (fun p : D.ReducedBuilding × Submodule κ A => (p.1,p.2.map LinearMap.id)) '' O = R at t
  simpa using t

theorem Constructed.common (a : Constructed h ext A O) : commonOrbit h ext A = O := by
  ext p
  exact ⟨fun ⟨_,b,m⟩ => b.eq a ▸ m,fun m => ⟨O,a,m⟩⟩

variable (h ext)
    (hp : ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0)
    (pro : ∀ y s, IsProPSubgroup (ringChar 𝓀[F]) (strict h y s))
    (contracts : ∀ P U, IsParabolicPair (G := G) P U → Contracts P U)
    (esc : Escape q (radicals (ProperPair G)))
    (ks : LocalSplittingsStatement.{u,v})

include hp pro contracts esc ks
theorem common_constructed {χ : q.ker →* κˣ} (a : GenuineCuspidal (ProperPair G) χ A) :
    Constructed h ext A (commonOrbit h ext A) := by
  obtain ⟨Y,b⟩ := select_history h hp pro (center_fg D.isConnectedReductive)
    contracts ext esc ks A a
  rw [b.common]
  exact b

end CuspidalInduction
