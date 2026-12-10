import Langlands.AbelianScheme.Tate.WeilGeometricTransportProof
import Langlands.AbelianScheme.Tate.TwistRationalPrimeTransport
import Langlands.AbelianScheme.Tate.PrimeTransport
import Langlands.AbelianScheme.Tate.RationalPrimeHom
import Langlands.Shimura.PEL.HarrisKottwitzAssembleWeilFrame
import Langlands.Shimura.PEL.FormIsoTransport

/-! # Path transport of prime-adic Weil frames -/

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.AbelianScheme.Tate.PrimeAdic

open Langlands.AlgebraicGeometry.FiniteEtale

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
  {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (htor : TorsionFiniteEtaleStatement.{u}) {A B : AbelianScheme S}
  (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))

/-- Prime-adic path transport is natural for rationalized homomorphisms. -/
theorem rationalTransport_rationalHomMap (f : Rationalization.Hom A B)
    (e : fiberFunctor s hs ≅ fiberFunctor t ht) (x : Rational A (Over.mk s) p) :
    rationalTransport htor B p hu e (rationalHomMap (Over.mk s) p f x) =
      rationalHomMap (Over.mk t) p f (rationalTransport htor A p hu e x) := by
  induction f using TensorProduct.inductionOn with
  | tmul q f =>
    simp only [rationalHomMap_tmul, LinearMap.smul_apply, map_rat_smul]
    exact congrArg (fun y => q • y) (rationalTransport_map htor p hu f e x)
  | add f f' hf hf' => simp_all

end Langlands.AbelianScheme.Tate.PrimeAdic

namespace Langlands.TateTwist.Geometry

open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.GroupScheme (mu)

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']

/-- Canonical comparison of the section-ring prime-adic twist with the point-field twist. -/
def sectionPrimeEquiv (s : Spec (.of Ω) ⟶ S) (p : ℕ) [Fact p.Prime] :
    TateTwist.Rational Γ((Over.mk s).left, ⊤) p ≃ₗ[ℚ_[p]] TateTwist.Rational Ω p :=
  LinearEquiv.ofLinearMap (TateTwist.rationalMap p (Scheme.ΓSpecIso (.of Ω)).hom.hom)
    (TateTwist.rationalMap p (Scheme.ΓSpecIso (.of Ω)).inv.hom)
    (by
      rw [← TateTwist.rationalMap_comp, ← CommRingCat.hom_comp, Iso.inv_hom_id]
      exact TateTwist.rationalMap_id p)
    (by
      rw [← TateTwist.rationalMap_comp, ← CommRingCat.hom_comp, Iso.hom_inv_id]
      exact TateTwist.rationalMap_id p)

@[simp] theorem sectionPrimeEquiv_apply (s : Spec (.of Ω) ⟶ S) (p : ℕ) [Fact p.Prime]
    (x : TateTwist.Rational Γ((Over.mk s).left, ⊤) p) :
    sectionPrimeEquiv s p x = TateTwist.rationalMap p (Scheme.ΓSpecIso (.of Ω)).hom.hom x :=
  rfl

variable {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
  {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (p : ℕ) [Fact p.Prime]
  [hμfin : ∀ n : ℕ, IsFinite (mu S (p ^ n)).X.hom]
  [hμet : ∀ n : ℕ, Etale (mu S (p ^ n)).X.hom]

/-- Transport of the section-ring prime-adic twist by the canonical point-field
comparisons. -/
def sectionPrimeTransport (δ : fiberFunctor s hs ≅ fiberFunctor t ht) :
    TateTwist.Rational Γ((Over.mk s).left, ⊤) p ≃ₗ[ℚ_[p]]
      TateTwist.Rational Γ((Over.mk t).left, ⊤) p :=
  (sectionPrimeEquiv s p).trans
    ((rationalPrimeTransport p (hμfin := hμfin) (hμet := hμet) δ).trans
      (sectionPrimeEquiv t p).symm)

@[simp] theorem sectionPrimeTransport_apply (δ : fiberFunctor s hs ≅ fiberFunctor t ht)
    (x : TateTwist.Rational Γ((Over.mk s).left, ⊤) p) :
    sectionPrimeTransport p (hμfin := hμfin) (hμet := hμet) δ x =
      (sectionPrimeEquiv t p).symm
        (rationalPrimeTransport p (hμfin := hμfin) (hμet := hμet) δ
          (sectionPrimeEquiv s p x)) := rfl

end Langlands.TateTwist.Geometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.GroupScheme

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  {Ω Ω' : Type u} [Field Ω] [Field Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
  {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (htor : TorsionFiniteEtaleStatement.{u})
  (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
  [hμfin : ∀ n : ℕ, IsFinite (mu S (p ^ n)).X.hom]
  [hμet : ∀ n : ℕ, Etale (mu S (p ^ n)).X.hom]

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
  evaluationA stability composition unitCoherence associativity comparison symmetry
local notation "primePair" => primeWeilBilinearMap preservation composition unitCoherence
  associativity comparison symmetry stability hA MA evaluationA compatibility
local notation "primeRationalPair" => primeRationalWeilBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA MA evaluationA compatibility
local notation "primeAlong0" => primeRationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility

/-- Path compatibility of the integral prime-adic Weil pairing, after the canonical
section-ring comparisons at both points. -/
theorem primeTransportHom_primeWeilBilinearMap (δ : fiberFunctor s hs ≅ fiberFunctor t ht)
    (x : GroupScheme.Tate.PrimeAdic.Integral A.toGrp (Over.mk s) p)
    (y : GroupScheme.Tate.PrimeAdic.Integral (DA).toGrp (Over.mk s) p) :
    TateTwist.Geometry.primeTransportHom p (hμfin := hμfin) (hμet := hμet) δ
        (TateTwist.map p (Scheme.ΓSpecIso (.of Ω)).hom.hom (primePair (Over.mk s) p x y)) =
      TateTwist.map p (Scheme.ΓSpecIso (.of Ω')).hom.hom
        (primePair (Over.mk t) p (Tate.PrimeAdic.transport htor A p hu δ x)
          (Tate.PrimeAdic.transport htor (DA) p hu δ y)) := by
  apply Subtype.ext
  funext n
  exact levelTransport_finiteWeilLevelBilinearMap preservation composition unitCoherence
    associativity comparison symmetry stability hA geometryA MA evaluationA htor (p ^ n)
    (pow_pos (Fact.out : p.Prime).pos n) (hu n) δ (x.val n) (y.val n)

/-- Path compatibility of the rational prime-adic Weil pairing. -/
theorem sectionPrimeTransport_primeRationalWeilBilinearMap
    (δ : fiberFunctor s hs ≅ fiberFunctor t ht)
    (x : Tate.PrimeAdic.Rational A (Over.mk s) p)
    (y : Tate.PrimeAdic.Rational (DA) (Over.mk s) p) :
    TateTwist.Geometry.sectionPrimeTransport p (hμfin := hμfin) (hμet := hμet) δ
        (primeRationalPair (Over.mk s) p x y) =
      primeRationalPair (Over.mk t) p (Tate.PrimeAdic.rationalTransport htor A p hu δ x)
        (Tate.PrimeAdic.rationalTransport htor (DA) p hu δ y) := by
  rw [TateTwist.Geometry.sectionPrimeTransport_apply, LinearEquiv.symm_apply_eq]
  induction x using TensorProduct.inductionOn with
  | tmul q x =>
    induction y using TensorProduct.inductionOn with
    | tmul r y =>
      rw [primeRationalWeilBilinearMap_tmul, Tate.PrimeAdic.rationalTransport_tmul,
        Tate.PrimeAdic.rationalTransport_tmul, primeRationalWeilBilinearMap_tmul,
        TateTwist.Geometry.sectionPrimeEquiv_apply, TateTwist.Geometry.sectionPrimeEquiv_apply,
        TateTwist.rationalMap_tmul, TateTwist.rationalMap_tmul]
      change (q * r) ⊗ₜ[ℤ_[p]] TateTwist.Geometry.primeTransportHom p
          (hμfin := hμfin) (hμet := hμet) δ
          (TateTwist.map p (Scheme.ΓSpecIso (.of Ω)).hom.hom (primePair (Over.mk s) p x y)) = _
      rw [primeTransportHom_primeWeilBilinearMap preservation composition unitCoherence
        associativity comparison symmetry stability hA geometryA MA evaluationA compatibility
        htor p hu δ x y]
    | add y y' hy hy' => simp only [map_add, hy, hy']
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

/-- Path compatibility of the rational prime-adic Weil pairing pulled back along a
rationalized homomorphism to the dual. -/
theorem sectionPrimeTransport_primeRationalWeilAlongHom0BilinearMap
    (lam : Hom0 A (DA)) (δ : fiberFunctor s hs ≅ fiberFunctor t ht)
    (x y : Tate.PrimeAdic.Rational A (Over.mk s) p) :
    TateTwist.Geometry.sectionPrimeTransport p (hμfin := hμfin) (hμet := hμet) δ
        (primeAlong0 (Over.mk s) p lam x y) =
      primeAlong0 (Over.mk t) p lam (Tate.PrimeAdic.rationalTransport htor A p hu δ x)
        (Tate.PrimeAdic.rationalTransport htor A p hu δ y) := by
  rw [primeRationalWeilAlongHom0BilinearMap_apply, primeRationalWeilAlongHom0BilinearMap_apply,
    sectionPrimeTransport_primeRationalWeilBilinearMap preservation composition unitCoherence
      associativity comparison symmetry stability hA geometryA MA evaluationA compatibility
      htor p hu δ]
  congr 1
  exact Tate.PrimeAdic.rationalTransport_rationalHomMap htor p hu lam δ y

end Langlands.AbelianScheme

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Global Langlands.AbelianScheme Langlands.Shimura.PEL
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.GroupScheme (mu)

section Algebra

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
  {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S)
  (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
  {B : Type v} [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End A)

/-- Prime-adic path transport intertwines the tensor-algebra actions at both points. -/
theorem rationalTransport_primeTateAlgebraAction (a : B ⊗[ℚ] ℚ_[p])
    (δ : fiberFunctor s hs ≅ fiberFunctor t ht)
    (x : Tate.PrimeAdic.Rational A (Over.mk s) p) :
    Tate.PrimeAdic.rationalTransport htor A p hu δ
        (primeTateAlgebraAction p B A (Over.mk s) i a x) =
      primeTateAlgebraAction p B A (Over.mk t) i a
        (Tate.PrimeAdic.rationalTransport htor A p hu δ x) := by
  induction a using TensorProduct.inductionOn with
  | tmul d c =>
    rw [primeTateAlgebraAction_tmul, primeTateAlgebraAction_tmul,
      Tate.PrimeAdic.rationalTransport_rationalHomMap, map_smul]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- Prime-adic path transport as an equivalence over the tensor algebra. -/
def primeTateAlgebraTransport (δ : fiberFunctor s hs ≅ fiberFunctor t ht) :
    letI := primeTateAlgebraModule p B A (Over.mk s) i
    letI := primeTateAlgebraModule p B A (Over.mk t) i
    Tate.PrimeAdic.Rational A (Over.mk s) p ≃ₗ[B ⊗[ℚ] ℚ_[p]]
      Tate.PrimeAdic.Rational A (Over.mk t) p := by
  letI := primeTateAlgebraModule p B A (Over.mk s) i
  letI := primeTateAlgebraModule p B A (Over.mk t) i
  exact { (Tate.PrimeAdic.rationalTransport htor A p hu δ).toEquiv with
    map_add' := (Tate.PrimeAdic.rationalTransport htor A p hu δ).map_add
    map_smul' := fun a x => rationalTransport_primeTateAlgebraAction htor A p hu i a δ x }

@[simp] theorem primeTateAlgebraTransport_apply (δ : fiberFunctor s hs ≅ fiberFunctor t ht)
    (x : Tate.PrimeAdic.Rational A (Over.mk s) p) :
    primeTateAlgebraTransport htor A p hu i δ x =
      Tate.PrimeAdic.rationalTransport htor A p hu δ x := rfl

end Algebra

section Frame

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  {Ω Ω' : Type u} [Field Ω] [Field Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)}
  {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (htor : TorsionFiniteEtaleStatement.{u})
  (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
  [hμfin : ∀ n : ℕ, IsFinite (mu S (p ^ n)).X.hom]
  [hμet : ∀ n : ℕ, Etale (mu S (p ^ n)).X.hom]
  (lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry))
  (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End A)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  (ψ : LinearMap.BilinForm ℚ V)

/-- Transport a prime-adic Weil frame along a geometric path, by prime-adic Tate
transport on the target and roots-of-unity transport on the value module. -/
def PrimeWeilHom0Frame.pathEquiv (δ : fiberFunctor s hs ≅ fiberFunctor t ht) :
    PrimeWeilHom0Frame p preservation composition unitCoherence associativity comparison
        symmetry stability hA geometryA MA evaluationA compatibility (Over.mk s) lam B i V ψ ≃
      PrimeWeilHom0Frame p preservation composition unitCoherence associativity comparison
        symmetry stability hA geometryA MA evaluationA compatibility (Over.mk t) lam B i V ψ := by
  letI := scalarExtensionAlgebraModule B V ℚ_[p]
  letI := primeTateAlgebraModule p B A (Over.mk s) i
  letI := primeTateAlgebraModule p B A (Over.mk t) i
  refine FormIso.transport (primeTateAlgebraTransport htor A p hu i δ)
    (TateTwist.Geometry.sectionPrimeTransport p (hμfin := hμfin) (hμet := hμet) δ) ?_
  intro x y
  exact (sectionPrimeTransport_primeRationalWeilAlongHom0BilinearMap preservation composition
    unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
    compatibility htor p hu lam δ x y).symm

@[simp] theorem PrimeWeilHom0Frame.pathEquiv_apply (δ : fiberFunctor s hs ≅ fiberFunctor t ht)
    (ξ : PrimeWeilHom0Frame p preservation composition unitCoherence associativity comparison
        symmetry stability hA geometryA MA evaluationA compatibility (Over.mk s) lam B i V ψ)
    (x : ℚ_[p] ⊗[ℚ] V) :
    (PrimeWeilHom0Frame.pathEquiv preservation composition unitCoherence associativity
        comparison symmetry stability hA geometryA MA evaluationA compatibility htor p hu lam
        B i V ψ δ ξ).1 x =
      Tate.PrimeAdic.rationalTransport htor A p hu δ (ξ.1 x) := rfl

end Frame

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
