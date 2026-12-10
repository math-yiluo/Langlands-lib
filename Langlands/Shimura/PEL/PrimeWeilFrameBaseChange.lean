import Langlands.Shimura.PEL.PrimeWeilFrameLift
import Langlands.AbelianScheme.Tate.WeilPrimeBaseChange
import Langlands.AbelianScheme.PolarizedFiniteLevel.Pullback

/-! # Base change of integral prime-adic Weil frames -/

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.AbelianScheme.Tate.PrimeAdic

variable {S S' : Scheme.{u}} (f : S' ⟶ S) (A : AbelianScheme S) (T : Over S')
  (p : ℕ) [Fact p.Prime]

/-- Prime-adic Tate base change carries the integral image at `T` exactly onto the integral
image at `T` viewed over the original base. -/
theorem rationalBaseChange_mem_integralImage_iff
    (y : Rational ((AbelianScheme.baseChange f).obj A) T p) :
    rationalBaseChange f A T p y ∈
        GroupScheme.Tate.PrimeAdic.integralImage A.toGrp ((Over.map f).obj T) p ↔
      y ∈ GroupScheme.Tate.PrimeAdic.integralImage
        ((AbelianScheme.baseChange f).obj A).toGrp T p := by
  simp only [GroupScheme.Tate.PrimeAdic.mem_integralImage]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(integralBaseChange f A T p).symm x, (rationalBaseChange f A T p).injective ?_⟩
    rw [← hx]
    change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]]
        integralBaseChange f A T p ((integralBaseChange f A T p).symm x) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x
    rw [LinearEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    exact ⟨integralBaseChange f A T p x, rfl⟩

end Langlands.AbelianScheme.Tate.PrimeAdic

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

section Algebra

variable {S S' : Scheme.{u}} (f : S' ⟶ S) (A : AbelianScheme S) (T : Over S')
  (p : ℕ) [Fact p.Prime] {B : Type v} [Ring B] [Algebra ℚ B]
  (i : B →ₐ[ℚ] Rationalization.End A)

/-- Prime-adic Tate base change intertwines the tensor-algebra action of the base-changed
action with that of the original action. -/
theorem rationalBaseChange_primeTateAlgebraAction (a : B ⊗[ℚ] ℚ_[p])
    (x : Tate.PrimeAdic.Rational ((baseChange f).obj A) T p) :
    Tate.PrimeAdic.rationalBaseChange f A T p
        (primeTateAlgebraAction p B ((baseChange f).obj A) T
          ((rationalBaseChangeEnd f A).comp i) a x) =
      primeTateAlgebraAction p B A ((Over.map f).obj T) i a
        (Tate.PrimeAdic.rationalBaseChange f A T p x) := by
  induction a using TensorProduct.inductionOn with
  | tmul d c =>
    rw [primeTateAlgebraAction_tmul, primeTateAlgebraAction_tmul,
      ← (Tate.PrimeAdic.rationalBaseChange f A T p).map_smul c x]
    exact Tate.PrimeAdic.rationalBaseChange_homMap f T p (i d).asHom (c • x)
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']

/-- Prime-adic Tate base change as an equivalence over the tensor algebra. -/
def primeTateAlgebraBaseChange :
    letI := primeTateAlgebraModule p B ((baseChange f).obj A) T
      ((rationalBaseChangeEnd f A).comp i)
    letI := primeTateAlgebraModule p B A ((Over.map f).obj T) i
    Tate.PrimeAdic.Rational ((baseChange f).obj A) T p ≃ₗ[B ⊗[ℚ] ℚ_[p]]
      Tate.PrimeAdic.Rational A ((Over.map f).obj T) p := by
  letI := primeTateAlgebraModule p B ((baseChange f).obj A) T
    ((rationalBaseChangeEnd f A).comp i)
  letI := primeTateAlgebraModule p B A ((Over.map f).obj T) i
  exact { (Tate.PrimeAdic.rationalBaseChange f A T p).toEquiv with
    map_add' := (Tate.PrimeAdic.rationalBaseChange f A T p).map_add
    map_smul' := fun a x => rationalBaseChange_primeTateAlgebraAction f A T p i a x }

@[simp] theorem primeTateAlgebraBaseChange_apply
    (x : Tate.PrimeAdic.Rational ((baseChange f).obj A) T p) :
    primeTateAlgebraBaseChange f A T p i x = Tate.PrimeAdic.rationalBaseChange f A T p x := rfl

/-- Prime-adic Tate base change at a geometric point `s` of the new base, as an equivalence
over the tensor algebra, with target written at the composite point `s ≫ f`. -/
def primeTateAlgebraPointBaseChange {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S') :
    letI := primeTateAlgebraModule p B ((baseChange f).obj A) (Over.mk s)
      ((rationalBaseChangeEnd f A).comp i)
    letI := primeTateAlgebraModule p B A (Over.mk (s ≫ f)) i
    Tate.PrimeAdic.Rational ((baseChange f).obj A) (Over.mk s) p ≃ₗ[B ⊗[ℚ] ℚ_[p]]
      Tate.PrimeAdic.Rational A (Over.mk (s ≫ f)) p := by
  letI := primeTateAlgebraModule p B ((baseChange f).obj A) (Over.mk s)
    ((rationalBaseChangeEnd f A).comp i)
  letI := primeTateAlgebraModule p B A (Over.mk (s ≫ f)) i
  exact { (Tate.PrimeAdic.rationalBaseChange f A (Over.mk s) p).toEquiv with
    map_add' := (Tate.PrimeAdic.rationalBaseChange f A (Over.mk s) p).map_add
    map_smul' := fun a x =>
      rationalBaseChange_primeTateAlgebraAction f A (Over.mk s) p i a x }

@[simp] theorem primeTateAlgebraPointBaseChange_apply {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ S')
    (x : Tate.PrimeAdic.Rational ((baseChange f).obj A) (Over.mk s) p) :
    primeTateAlgebraPointBaseChange f A p i s x =
      Tate.PrimeAdic.rationalBaseChange f A (Over.mk s) p x := rfl

end Algebra

section Frame

variable {S S' : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace S']
  (P : Prerequisites.{0}) {A : AbelianScheme S} (W : DualWitness A) (f : S' ⟶ S)
  (W' : DualWitness ((baseChange f).obj A))
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (p : ℕ) [Fact p.Prime] (lam : A ⟶ W.dual P)
  (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End A)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  (ψ : LinearMap.BilinForm ℚ V)

/-- The prime-adic Weil form along the pulled-back polarization is the form along the
original polarization after prime-adic Tate base change. -/
theorem primeRationalWeilAlongHom0BilinearMap_pullbackMap (T : Over S')
    (x y : Tate.PrimeAdic.Rational ((baseChange f).obj A) T p) :
    primeRationalWeilAlongHom0BilinearMap P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W'.hasDual W'.geometry
        W'.inverseBundle W'.evaluation compatibility T p
        (Rationalization.ofHom (W.pullbackMap P f W' lam)) x y =
      primeRationalWeilAlongHom0BilinearMap P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
        W.inverseBundle W.evaluation compatibility ((Over.map f).obj T) p
        (Rationalization.ofHom lam) (Tate.PrimeAdic.rationalBaseChange f A T p x)
        (Tate.PrimeAdic.rationalBaseChange f A T p y) :=
  primeRationalWeilAlongHom0BilinearMap_baseChange_ofHom f A P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.universality
    W.hasDual W.geometry W.inverseBundle W.evaluation W'.hasDual W'.geometry
    W'.inverseBundle W'.evaluation T p compatibility lam x y

/-- Prime-adic Tate base change identifies the Weil frames of the pulled-back abelian
scheme at a geometric point with the Weil frames of the original one at the composite
point. -/
def PrimeWeilHom0Frame.baseChangeEquiv {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S') :
    PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility (Over.mk s)
        (Rationalization.ofHom (W.pullbackMap P f W' lam)) B
        ((rationalBaseChangeEnd f A).comp i) V ψ ≃
      PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
        W.evaluation compatibility (Over.mk (s ≫ f)) (Rationalization.ofHom lam) B i V ψ := by
  letI := scalarExtensionAlgebraModule B V ℚ_[p]
  letI := primeTateAlgebraModule p B ((baseChange f).obj A) (Over.mk s)
    ((rationalBaseChangeEnd f A).comp i)
  letI := primeTateAlgebraModule p B A (Over.mk (s ≫ f)) i
  refine FormIso.transport (primeTateAlgebraPointBaseChange f A p i s)
    (LinearEquiv.refl ℚ_[p] (TateTwist.Rational Γ(Spec (.of Ω), ⊤) p)) ?_
  intro x y
  exact (primeRationalWeilAlongHom0BilinearMap_pullbackMap P W f W' compatibility p lam
    (Over.mk s) x y).symm

@[simp] theorem PrimeWeilHom0Frame.baseChangeEquiv_apply {Ω : Type} [Field Ω]
    (s : Spec (.of Ω) ⟶ S')
    (ξ : PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility (Over.mk s)
        (Rationalization.ofHom (W.pullbackMap P f W' lam)) B
        ((rationalBaseChangeEnd f A).comp i) V ψ)
    (x : ℚ_[p] ⊗[ℚ] V) :
    (PrimeWeilHom0Frame.baseChangeEquiv P W f W' compatibility p lam B i V ψ s ξ).1 x =
      Tate.PrimeAdic.rationalBaseChange f A (Over.mk s) p (ξ.1 x) := rfl

/-- Base change preserves and reflects integrality of a frame for a lattice. -/
theorem PrimeWeilHom0Frame.isIntegralFor_baseChangeEquiv_iff {Ω : Type} [Field Ω]
    (s : Spec (.of Ω) ⟶ S')
    (ξ : PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility (Over.mk s)
        (Rationalization.ofHom (W.pullbackMap P f W' lam)) B
        ((rationalBaseChangeEnd f A).comp i) V ψ)
    (Lat : Submodule ℤ V) :
    (PrimeWeilHom0Frame.baseChangeEquiv P W f W' compatibility p lam B i V ψ s ξ).IsIntegralFor
        P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
        P.stability W.hasDual W.geometry W.inverseBundle W.evaluation compatibility p
        (Rationalization.ofHom lam) Lat ↔
      ξ.IsIntegralFor P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility p (Rationalization.ofHom (W.pullbackMap P f W' lam))
        Lat := by
  refine forall_congr' fun x => ?_
  exact iff_congr
    (Tate.PrimeAdic.rationalBaseChange_mem_integralImage_iff f A (Over.mk s) p (ξ.1 x))
    Iff.rfl

/-- A frame of the pulled-back abelian scheme reduces to the pulled-back torsion sections
exactly when its base change reduces to the original sections. -/
theorem PrimeWeilHom0Frame.reducesTo_baseChangeEquiv_iff {Ω : Type} [Field Ω]
    (s : Spec (.of Ω) ⟶ S')
    (ξ : PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility (Over.mk s)
        (Rationalization.ofHom (W.pullbackMap P f W' lam)) B
        ((rationalBaseChangeEnd f A).comp i) V ψ)
    (N : ℕ) {g : ℕ} (b : Fin (2 * g) → V) (wl : SectionTuple A g (p ^ N)) :
    (PrimeWeilHom0Frame.baseChangeEquiv P W f W' compatibility p lam B i V ψ s ξ).ReducesTo
        P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
        P.stability W.hasDual W.geometry W.inverseBundle W.evaluation compatibility p
        (Rationalization.ofHom lam) N b wl ↔
      ξ.ReducesTo P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility p (Rationalization.ofHom (W.pullbackMap P f W' lam))
        N b (pullbackTuple f wl) := by
  constructor
  · intro h k
    obtain ⟨z, hz, hev⟩ := h k
    refine ⟨(Tate.PrimeAdic.integralBaseChange f A (Over.mk s) p).symm z, ?_, ?_⟩
    · apply (Tate.PrimeAdic.rationalBaseChange f A (Over.mk s) p).injective
      refine Eq.trans ?_ hz
      change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] Tate.PrimeAdic.integralBaseChange f A (Over.mk s) p
          ((Tate.PrimeAdic.integralBaseChange f A (Over.mk s) p).symm z) =
        (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z
      rw [LinearEquiv.apply_symm_apply]
    · apply (GroupScheme.Tate.levelBaseChange f A.toGrp (Over.mk s) (p ^ N)).injective
      calc _ = Tate.PrimeAdic.evaluation A (Over.mk (s ≫ f)) p N
              (Tate.PrimeAdic.integralBaseChange f A (Over.mk s) p
                ((Tate.PrimeAdic.integralBaseChange f A (Over.mk s) p).symm z)) := rfl
        _ = fibreTuple wl (s ≫ f) k := by
          rw [LinearEquiv.apply_symm_apply]
          exact hev
        _ = _ := (fibreTuple_pullback f wl s k).symm
  · intro h k
    obtain ⟨z, hz, hev⟩ := h k
    refine ⟨Tate.PrimeAdic.integralBaseChange f A (Over.mk s) p z, ?_, ?_⟩
    · rw [PrimeWeilHom0Frame.baseChangeEquiv_apply, ← hz]
      rfl
    · exact (congrArg (GroupScheme.Tate.levelBaseChange f A.toGrp (Over.mk s) (p ^ N)) hev).trans
        (fibreTuple_pullback f wl s k)

/-- Existence of an integral frame at a geometric point of the new base is existence of an
integral frame at its composite point. -/
theorem hasIntegralPrimeFrame_baseChange_iff (Lat : Submodule ℤ V)
    (a : HarrisGeometricPoint S') :
    HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility p (Rationalization.ofHom (W.pullbackMap P f W' lam)) B
        ((rationalBaseChangeEnd f A).comp i) V ψ Lat a ↔
      HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle W.evaluation
        compatibility p (Rationalization.ofHom lam) B i V ψ Lat (a.comp f) := by
  constructor
  · rintro ⟨ξ, hξ⟩
    exact ⟨PrimeWeilHom0Frame.baseChangeEquiv P W f W' compatibility p lam B i V ψ a.hom ξ,
      (PrimeWeilHom0Frame.isIntegralFor_baseChangeEquiv_iff P W f W' compatibility p lam B i V
        ψ a.hom ξ Lat).mpr hξ⟩
  · rintro ⟨ξ, hξ⟩
    refine ⟨(PrimeWeilHom0Frame.baseChangeEquiv P W f W' compatibility p lam B i V ψ
      a.hom).symm ξ, ?_⟩
    have h := PrimeWeilHom0Frame.isIntegralFor_baseChangeEquiv_iff P W f W' compatibility p
      lam B i V ψ a.hom
      ((PrimeWeilHom0Frame.baseChangeEquiv P W f W' compatibility p lam B i V ψ a.hom).symm ξ)
      Lat
    rw [Equiv.apply_symm_apply] at h
    exact h.mp hξ

/-- The same for integral frames reducing to torsion sections, with the sections pulled
back. -/
theorem hasIntegralPrimeFrameReducingTo_baseChange_iff (Lat : Submodule ℤ V) (N : ℕ)
    {g : ℕ} (b : Fin (2 * g) → V) (wl : SectionTuple A g (p ^ N))
    (a : HarrisGeometricPoint S') :
    HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W'.hasDual W'.geometry
        W'.inverseBundle W'.evaluation compatibility p
        (Rationalization.ofHom (W.pullbackMap P f W' lam)) B
        ((rationalBaseChangeEnd f A).comp i) V ψ Lat N b (pullbackTuple f wl) a ↔
      HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
        W.inverseBundle W.evaluation compatibility p (Rationalization.ofHom lam) B i V ψ Lat
        N b wl (a.comp f) := by
  constructor
  · rintro ⟨ξ, hξ, hred⟩
    exact ⟨PrimeWeilHom0Frame.baseChangeEquiv P W f W' compatibility p lam B i V ψ a.hom ξ,
      (PrimeWeilHom0Frame.isIntegralFor_baseChangeEquiv_iff P W f W' compatibility p lam B i V
        ψ a.hom ξ Lat).mpr hξ,
      (PrimeWeilHom0Frame.reducesTo_baseChangeEquiv_iff P W f W' compatibility p lam B i V ψ
        a.hom ξ N b wl).mpr hred⟩
  · rintro ⟨ξ, hξ, hred⟩
    let e := PrimeWeilHom0Frame.baseChangeEquiv P W f W' compatibility p lam B i V ψ a.hom
    have h := PrimeWeilHom0Frame.isIntegralFor_baseChangeEquiv_iff P W f W' compatibility p
      lam B i V ψ a.hom (e.symm ξ) Lat
    have h' := PrimeWeilHom0Frame.reducesTo_baseChangeEquiv_iff P W f W' compatibility p
      lam B i V ψ a.hom (e.symm ξ) N b wl
    rw [Equiv.apply_symm_apply] at h h'
    exact ⟨e.symm ξ, h.mp hξ, h'.mp hred⟩

end Frame

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
