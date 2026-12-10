import Langlands.Shimura.PEL.HarrisAwayFrameTuple
import Langlands.Shimura.PEL.PrimeWeilFramePath
import Langlands.Shimura.PEL.HarrisIntegralLevelSectionsPoint
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricPathProof
import Langlands.Algebra.PadicLatticeDescent
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.GroupScheme.MuFiniteEtaleProof

/-! # Integral prime-adic Weil frames reducing to torsion sections, along paths -/

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Global Langlands.AbelianScheme Langlands.Shimura.PEL
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.GroupScheme (mu)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

section Frame

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  {S : Scheme.{0}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (p : ℕ) [Fact p.Prime]
  (lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry))
  {B : Type v} [Ring B] [Algebra ℚ B] {i : B →ₐ[ℚ] Rationalization.End A}
  {V : Type w} [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  {ψ : LinearMap.BilinForm ℚ V}

/-- A prime-adic Weil frame at a point carries the `ℤ_p`-span of a lattice `Lat` exactly onto
the integral prime-adic Tate module. -/
def PrimeWeilHom0Frame.IsIntegralFor {Ω : Type} [Field Ω] {s : Spec (.of Ω) ⟶ S}
    (ξ : PrimeWeilHom0Frame p preservation composition unitCoherence associativity comparison
      symmetry stability hA geometryA MA evaluationA compatibility (Over.mk s) lam B i V ψ)
    (Lat : Submodule ℤ V) : Prop :=
  ∀ x, ξ.1 x ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp (Over.mk s) p ↔
    x ∈ Algebra.PadicLattice.padicSpan p (TensorProduct.mk ℚ ℚ_[p] V 1) Lat

/-- The frame values at the vectors `1 ⊗ b k` have integral lifts whose level-`p ^ N`
coordinates are the values at the point of the torsion sections `w k` over the base. -/
def PrimeWeilHom0Frame.ReducesTo {Ω : Type} [Field Ω] {s : Spec (.of Ω) ⟶ S}
    (ξ : PrimeWeilHom0Frame p preservation composition unitCoherence associativity comparison
      symmetry stability hA geometryA MA evaluationA compatibility (Over.mk s) lam B i V ψ)
    (N : ℕ) {κ : Type*} (b : κ → V)
    (w : κ → GroupScheme.Tate.Level A.toGrp (Over.mk (𝟙 S)) (p ^ N)) : Prop :=
  ∀ k, ∃ z : Tate.PrimeAdic.Integral A (Over.mk s) p,
    Tate.PrimeAdic.toRational A (Over.mk s) p z = ξ.1 ((1 : ℚ_[p]) ⊗ₜ[ℚ] b k) ∧
      Tate.PrimeAdic.evaluation A (Over.mk s) p N z =
        GroupScheme.Tate.levelRestrict A.toGrp
          (Over.homMk s (by simp) : Over.mk s ⟶ Over.mk (𝟙 S)) (p ^ N) (w k)

variable {Ω Ω' : Type} [Field Ω] [Field Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
  {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (htor : TorsionFiniteEtaleStatement.{0})
  (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
  [hμfin : ∀ n : ℕ, IsFinite (mu S (p ^ n)).X.hom]
  [hμet : ∀ n : ℕ, Etale (mu S (p ^ n)).X.hom]

/-- Path transport of a frame preserves integrality for a lattice. -/
theorem PrimeWeilHom0Frame.isIntegralFor_pathEquiv_iff
    (δ : fiberFunctor s hs ≅ fiberFunctor t ht)
    (ξ : PrimeWeilHom0Frame p preservation composition unitCoherence associativity comparison
      symmetry stability hA geometryA MA evaluationA compatibility (Over.mk s) lam B i V ψ)
    (Lat : Submodule ℤ V) :
    (PrimeWeilHom0Frame.pathEquiv preservation composition unitCoherence associativity
        comparison symmetry stability hA geometryA MA evaluationA compatibility htor p hu lam
        B i V ψ δ ξ).IsIntegralFor preservation composition unitCoherence associativity
        comparison symmetry stability hA geometryA MA evaluationA compatibility p lam Lat ↔
      ξ.IsIntegralFor preservation composition unitCoherence associativity comparison symmetry
        stability hA geometryA MA evaluationA compatibility p lam Lat := by
  refine forall_congr' fun x => ?_
  rw [PrimeWeilHom0Frame.pathEquiv_apply,
    Tate.PrimeAdic.rationalTransport_mem_integralImage_iff]

/-- Path transport of a frame preserves its reduction to torsion sections over the base. -/
theorem PrimeWeilHom0Frame.reducesTo_pathEquiv
    (δ : fiberFunctor s hs ≅ fiberFunctor t ht)
    (ξ : PrimeWeilHom0Frame p preservation composition unitCoherence associativity comparison
      symmetry stability hA geometryA MA evaluationA compatibility (Over.mk s) lam B i V ψ)
    (N : ℕ) {κ : Type*} (b : κ → V)
    (w : κ → GroupScheme.Tate.Level A.toGrp (Over.mk (𝟙 S)) (p ^ N))
    (hξ : ξ.ReducesTo preservation composition unitCoherence associativity comparison symmetry
      stability hA geometryA MA evaluationA compatibility p lam N b w) :
    (PrimeWeilHom0Frame.pathEquiv preservation composition unitCoherence associativity
        comparison symmetry stability hA geometryA MA evaluationA compatibility htor p hu lam
        B i V ψ δ ξ).ReducesTo preservation composition unitCoherence associativity
        comparison symmetry stability hA geometryA MA evaluationA compatibility p lam N b w := by
  intro k
  obtain ⟨z, hz, hev⟩ := hξ k
  refine ⟨Tate.PrimeAdic.transport htor A p hu δ z, ?_, ?_⟩
  · rw [Tate.PrimeAdic.toRational_transport, hz, PrimeWeilHom0Frame.pathEquiv_apply]
  · rw [show Tate.PrimeAdic.evaluation A (Over.mk t) p N
        (Tate.PrimeAdic.transport htor A p hu δ z) =
        Tate.levelTransport htor A (p ^ N) (pow_pos (Fact.out : p.Prime).pos N) (hu N) δ
          (Tate.PrimeAdic.evaluation A (Over.mk s) p N z) from rfl, hev]
    exact HarrisPolarizedWeilLevel.levelTransport_levelRestrict_global htor A
      ⟨p ^ N, pow_pos (Fact.out : p.Prime).pos N, trivial⟩ (hu N) δ (w k)

end Frame

section Connected

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  {S : Scheme.{0}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (p : ℕ) [Fact p.Prime]
  (lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry))
  (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End A)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  (ψ : LinearMap.BilinForm ℚ V)

/-- At a geometric point there is a prime-adic Weil frame that is integral for `Lat`. -/
def HasIntegralPrimeFrame (Lat : Submodule ℤ V) (a : HarrisGeometricPoint S) : Prop :=
  ∃ ξ : PrimeWeilHom0Frame p preservation composition unitCoherence associativity comparison
      symmetry stability hA geometryA MA evaluationA compatibility (Over.mk a.hom) lam B i V ψ,
    ξ.IsIntegralFor preservation composition unitCoherence associativity comparison symmetry
      stability hA geometryA MA evaluationA compatibility p lam Lat

/-- At a geometric point there is a prime-adic Weil frame that is integral for `Lat` and
reduces at level `p ^ N` to the torsion sections `w` at the vectors `b`. -/
def HasIntegralPrimeFrameReducingTo (Lat : Submodule ℤ V) (N : ℕ) {κ : Type*} (b : κ → V)
    (w : κ → GroupScheme.Tate.Level A.toGrp (Over.mk (𝟙 S)) (p ^ N))
    (a : HarrisGeometricPoint S) : Prop :=
  ∃ ξ : PrimeWeilHom0Frame p preservation composition unitCoherence associativity comparison
      symmetry stability hA geometryA MA evaluationA compatibility (Over.mk a.hom) lam B i V ψ,
    ξ.IsIntegralFor preservation composition unitCoherence associativity comparison symmetry
        stability hA geometryA MA evaluationA compatibility p lam Lat ∧
      ξ.ReducesTo preservation composition unitCoherence associativity comparison symmetry
        stability hA geometryA MA evaluationA compatibility p lam N b w

variable [IsLocallyNoetherian S] [ConnectedSpace S]

omit [QuasiSeparatedSpace S] [IsLocallyNoetherian S] [ConnectedSpace S] in
private theorem mu_isFinite (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤))) (n : ℕ) :
    IsFinite (mu S (p ^ n)).X.hom :=
  (GroupScheme.muFiniteEtale S (p ^ n) (pow_pos (Fact.out : p.Prime).pos n) (hu n)).1

omit [QuasiSeparatedSpace S] [IsLocallyNoetherian S] [ConnectedSpace S] in
private theorem mu_etale (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤))) (n : ℕ) :
    Etale (mu S (p ^ n)).X.hom :=
  (GroupScheme.muFiniteEtale S (p ^ n) (pow_pos (Fact.out : p.Prime).pos n) (hu n)).2

/-- On a connected locally Noetherian base on which `p` is invertible, an integral
prime-adic Weil frame at one geometric point gives one at every geometric point. -/
theorem hasIntegralPrimeFrame_of_connected (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
    (Lat : Submodule ℤ V) {a : HarrisGeometricPoint S}
    (ha : HasIntegralPrimeFrame preservation composition unitCoherence associativity comparison
      symmetry stability hA geometryA MA evaluationA compatibility p lam B i V ψ Lat a)
    (c : HarrisGeometricPoint S) :
    HasIntegralPrimeFrame preservation composition unitCoherence associativity comparison
      symmetry stability hA geometryA MA evaluationA compatibility p lam B i V ψ Lat c := by
  have := mu_isFinite p hu
  have := mu_etale p hu
  obtain ⟨ξ, hξ⟩ := ha
  obtain ⟨δ⟩ := geometricPathExists a.hom c.hom a.finiteFibers c.finiteFibers
  exact ⟨PrimeWeilHom0Frame.pathEquiv preservation composition unitCoherence associativity
      comparison symmetry stability hA geometryA MA evaluationA compatibility
      torsionFiniteEtale p hu lam B i V ψ δ ξ,
    (PrimeWeilHom0Frame.isIntegralFor_pathEquiv_iff preservation composition unitCoherence
      associativity comparison symmetry stability hA geometryA MA evaluationA compatibility p
      lam torsionFiniteEtale hu δ ξ Lat).mpr hξ⟩

/-- On a connected locally Noetherian base on which `p` is invertible, an integral
prime-adic Weil frame reducing to given torsion sections at one geometric point gives one at
every geometric point. -/
theorem hasIntegralPrimeFrameReducingTo_of_connected
    (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤))) (Lat : Submodule ℤ V) (N : ℕ)
    {κ : Type*} (b : κ → V) (w : κ → GroupScheme.Tate.Level A.toGrp (Over.mk (𝟙 S)) (p ^ N))
    {a : HarrisGeometricPoint S}
    (ha : HasIntegralPrimeFrameReducingTo preservation composition unitCoherence associativity
      comparison symmetry stability hA geometryA MA evaluationA compatibility p lam B i V ψ Lat
      N b w a)
    (c : HarrisGeometricPoint S) :
    HasIntegralPrimeFrameReducingTo preservation composition unitCoherence associativity
      comparison symmetry stability hA geometryA MA evaluationA compatibility p lam B i V ψ Lat
      N b w c := by
  have := mu_isFinite p hu
  have := mu_etale p hu
  obtain ⟨ξ, hξ, hred⟩ := ha
  obtain ⟨δ⟩ := geometricPathExists a.hom c.hom a.finiteFibers c.finiteFibers
  exact ⟨PrimeWeilHom0Frame.pathEquiv preservation composition unitCoherence associativity
      comparison symmetry stability hA geometryA MA evaluationA compatibility
      torsionFiniteEtale p hu lam B i V ψ δ ξ,
    (PrimeWeilHom0Frame.isIntegralFor_pathEquiv_iff preservation composition unitCoherence
      associativity comparison symmetry stability hA geometryA MA evaluationA compatibility p
      lam torsionFiniteEtale hu δ ξ Lat).mpr hξ,
    PrimeWeilHom0Frame.reducesTo_pathEquiv preservation composition unitCoherence associativity
      comparison symmetry stability hA geometryA MA evaluationA compatibility p lam
      torsionFiniteEtale hu δ ξ N b w hred⟩

end Connected

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
