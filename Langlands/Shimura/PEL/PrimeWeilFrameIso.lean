import Langlands.Shimura.PEL.PrimeWeilFrameBaseChange
import Langlands.AbelianScheme.Tate.WeilPrimeAdjunction

/-! # Integral prime-adic Weil frames along isomorphisms of abelian schemes -/

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard

variable (P : Prerequisites.{u}) {S : Scheme.{u}} [QuasiSeparatedSpace S]
  {A B : AbelianScheme S} (WA : DualWitness A) (WB : DualWitness B)
  (compatibility : RelativeFiniteWeilTransitionStatement.{u}) (T : Over S)
  (p : ℕ) [Fact p.Prime]

/-- Pulling the prime-adic Weil form of `lam : B ⟶ B^∨` back along an actual homomorphism
`f : A ⟶ B` gives the prime-adic Weil form of `f ≫ lam ≫ f^∨ : A ⟶ A^∨`. -/
theorem primeRationalWeilAlongHom0BilinearMap_rationalMap (f : A ⟶ B) (lam : B ⟶ WB.dual P)
    (x y : Tate.PrimeAdic.Rational A T p) :
    primeRationalWeilAlongHom0BilinearMap P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability WB.hasDual WB.geometry
        WB.inverseBundle WB.evaluation compatibility T p (Rationalization.ofHom lam)
        (Tate.PrimeAdic.rationalMap T p f x) (Tate.PrimeAdic.rationalMap T p f y) =
      primeRationalWeilAlongHom0BilinearMap P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability WA.hasDual WA.geometry
        WA.inverseBundle WA.evaluation compatibility T p
        (Rationalization.ofHom (f ≫ lam ≫ WA.map P WB f)) x y := by
  obtain ⟨x, rfl⟩ := Tate.PrimeComparison.rationalFullToPrime_surjective T p A x
  obtain ⟨y, rfl⟩ := Tate.PrimeComparison.rationalFullToPrime_surjective T p A y
  rw [← Tate.PrimeAdic.rationalHomMap_ofHom, ← Tate.PrimeComparison.rationalFullToPrime_homMap,
    ← Tate.PrimeComparison.rationalFullToPrime_homMap,
    ← rationalFullToPrime_rationalWeilAlongHom0BilinearMap,
    ← rationalFullToPrime_rationalWeilAlongHom0BilinearMap]
  congr 1
  rw [rationalWeilAlongHom0BilinearMap_apply, rationalWeilAlongHom0BilinearMap_apply,
    rationalWeilBilinearMap_rationalHomMap P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability WA.hasDual WB.hasDual
      WA.inverseBundle WA.evaluation WB.inverseBundle WB.evaluation compatibility T
      (fun _ => True) WA.geometry WB.geometry (WA.additivity P WB)]
  congr 1
  simp only [Rationalization.ofHom_apply, dualHom0_tmul, Tate.rationalHomMap_tmul, one_smul]
  rw [Tate.rationalMap_comp, Tate.rationalMap_comp]
  rfl

end Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

section Algebra

variable {S : Scheme.{u}} {A A' : AbelianScheme S} (T : Over S)
  (p : ℕ) [Fact p.Prime] {B : Type v} [Ring B] [Algebra ℚ B]
  (i : B →ₐ[ℚ] Rationalization.End A) (i' : B →ₐ[ℚ] Rationalization.End A')

/-- An actual homomorphism intertwining two rational actions intertwines the induced
tensor-algebra actions on prime-adic rational Tate modules. -/
theorem rationalMap_primeTateAlgebraAction (c : A' ⟶ A)
    (hi : ∀ d, (i' d).asHom ≫ Rationalization.inclusion.map c =
      Rationalization.inclusion.map c ≫ (i d).asHom)
    (a : B ⊗[ℚ] ℚ_[p]) (x : Tate.PrimeAdic.Rational A' T p) :
    Tate.PrimeAdic.rationalMap T p c (primeTateAlgebraAction p B A' T i' a x) =
      primeTateAlgebraAction p B A T i a (Tate.PrimeAdic.rationalMap T p c x) := by
  induction a using TensorProduct.inductionOn with
  | tmul d q =>
    rw [primeTateAlgebraAction_tmul, primeTateAlgebraAction_tmul,
      ← (Tate.PrimeAdic.rationalMap T p c).map_smul q x,
      ← Tate.PrimeAdic.rationalHomMap_ofHom, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← Tate.PrimeAdic.rationalHomMap_comp,
      ← Tate.PrimeAdic.rationalHomMap_comp]
    exact congrArg (fun z => Tate.PrimeAdic.rationalHomMap T p z (q • x)) (hi d)
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']

/-- An actual isomorphism intertwining two rational actions, as an equivalence of
prime-adic rational Tate modules over the tensor algebra. -/
def primeTateAlgebraIso (c : A' ≅ A)
    (hi : ∀ d, (i' d).asHom ≫ Rationalization.inclusion.map c.hom =
      Rationalization.inclusion.map c.hom ≫ (i d).asHom) :
    letI := primeTateAlgebraModule p B A' T i'
    letI := primeTateAlgebraModule p B A T i
    Tate.PrimeAdic.Rational A' T p ≃ₗ[B ⊗[ℚ] ℚ_[p]] Tate.PrimeAdic.Rational A T p := by
  letI := primeTateAlgebraModule p B A' T i'
  letI := primeTateAlgebraModule p B A T i
  exact
    { toFun := Tate.PrimeAdic.rationalMap T p c.hom
      invFun := Tate.PrimeAdic.rationalMap T p c.inv
      left_inv := fun x => by
        rw [← LinearMap.comp_apply, ← Tate.PrimeAdic.rationalMap_comp, c.hom_inv_id,
          Tate.PrimeAdic.rationalMap_id, LinearMap.id_apply]
      right_inv := fun x => by
        rw [← LinearMap.comp_apply, ← Tate.PrimeAdic.rationalMap_comp, c.inv_hom_id,
          Tate.PrimeAdic.rationalMap_id, LinearMap.id_apply]
      map_add' := (Tate.PrimeAdic.rationalMap T p c.hom).map_add
      map_smul' := fun a x => rationalMap_primeTateAlgebraAction T p i i' c.hom hi a x }

@[simp] theorem primeTateAlgebraIso_apply (c : A' ≅ A)
    (hi : ∀ d, (i' d).asHom ≫ Rationalization.inclusion.map c.hom =
      Rationalization.inclusion.map c.hom ≫ (i d).asHom)
    (x : Tate.PrimeAdic.Rational A' T p) :
    primeTateAlgebraIso T p i i' c hi x = Tate.PrimeAdic.rationalMap T p c.hom x := rfl

/-- An actual isomorphism preserves and reflects membership in the integral image. -/
theorem rationalMap_mem_integralImage_iff_of_iso (c : A' ≅ A)
    (x : Tate.PrimeAdic.Rational A' T p) :
    Tate.PrimeAdic.rationalMap T p c.hom x ∈
        GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T p ↔
      x ∈ GroupScheme.Tate.PrimeAdic.integralImage A'.toGrp T p := by
  constructor
  · intro h
    have h' := GroupScheme.Tate.PrimeAdic.rationalMap_mem_integralImage T p
      (AbelianScheme.groupHom c.inv) h
    change Tate.PrimeAdic.rationalMap T p c.inv (Tate.PrimeAdic.rationalMap T p c.hom x) ∈ _
      at h'
    rwa [← LinearMap.comp_apply, ← Tate.PrimeAdic.rationalMap_comp, c.hom_inv_id,
      Tate.PrimeAdic.rationalMap_id, LinearMap.id_apply] at h'
  · exact GroupScheme.Tate.PrimeAdic.rationalMap_mem_integralImage T p
      (AbelianScheme.groupHom c.hom)

end Algebra

section Frame

variable {S : Scheme.{0}} [QuasiSeparatedSpace S]
  (P : Prerequisites.{0}) {A A' : AbelianScheme S} (W : DualWitness A) (W' : DualWitness A')
  (c : A' ≅ A)
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (p : ℕ) [Fact p.Prime] (lam : A ⟶ W.dual P) (lam' : A' ⟶ W'.dual P)
  (B : Type v) [Ring B] [Algebra ℚ B]
  (i : B →ₐ[ℚ] Rationalization.End A) (i' : B →ₐ[ℚ] Rationalization.End A')
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  (ψ : LinearMap.BilinForm ℚ V)

/-- Along an actual isomorphism `c : A' ≅ A` carrying the polarization `lam` back to `lam'`
and intertwining the rational actions, the prime-adic Tate map of `c` identifies Weil frames
of `A'` at a point with Weil frames of `A` at the same point. -/
def PrimeWeilHom0Frame.isoEquiv (hlam : lam' = c.hom ≫ lam ≫ W'.map P W c.hom)
    (hi : ∀ d, (i' d).asHom ≫ Rationalization.inclusion.map c.hom =
      Rationalization.inclusion.map c.hom ≫ (i d).asHom)
    {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S) :
    PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility (Over.mk s) (Rationalization.ofHom lam') B i' V ψ ≃
      PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
        W.evaluation compatibility (Over.mk s) (Rationalization.ofHom lam) B i V ψ := by
  letI := scalarExtensionAlgebraModule B V ℚ_[p]
  letI := primeTateAlgebraModule p B A' (Over.mk s) i'
  letI := primeTateAlgebraModule p B A (Over.mk s) i
  refine FormIso.transport (primeTateAlgebraIso (Over.mk s) p i i' c hi)
    (LinearEquiv.refl ℚ_[p] (TateTwist.Rational Γ(Spec (.of Ω), ⊤) p)) ?_
  intro x y
  rw [primeTateAlgebraIso_apply, primeTateAlgebraIso_apply,
    primeRationalWeilAlongHom0BilinearMap_rationalMap P W' W compatibility (Over.mk s) p c.hom
      lam x y, ← hlam]
  rfl

@[simp] theorem PrimeWeilHom0Frame.isoEquiv_apply
    (hlam : lam' = c.hom ≫ lam ≫ W'.map P W c.hom)
    (hi : ∀ d, (i' d).asHom ≫ Rationalization.inclusion.map c.hom =
      Rationalization.inclusion.map c.hom ≫ (i d).asHom)
    {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S)
    (ξ : PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility (Over.mk s) (Rationalization.ofHom lam') B i' V ψ)
    (x : ℚ_[p] ⊗[ℚ] V) :
    (PrimeWeilHom0Frame.isoEquiv P W W' c compatibility p lam lam' B i i' V ψ hlam hi s ξ).1 x =
      Tate.PrimeAdic.rationalMap (Over.mk s) p c.hom (ξ.1 x) := rfl

/-- Transport along an isomorphism preserves and reflects integrality for a lattice. -/
theorem PrimeWeilHom0Frame.isIntegralFor_isoEquiv_iff
    (hlam : lam' = c.hom ≫ lam ≫ W'.map P W c.hom)
    (hi : ∀ d, (i' d).asHom ≫ Rationalization.inclusion.map c.hom =
      Rationalization.inclusion.map c.hom ≫ (i d).asHom)
    {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S)
    (ξ : PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility (Over.mk s) (Rationalization.ofHom lam') B i' V ψ)
    (Lat : Submodule ℤ V) :
    (PrimeWeilHom0Frame.isoEquiv P W W' c compatibility p lam lam' B i i' V ψ hlam hi s
        ξ).IsIntegralFor P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle W.evaluation
        compatibility p (Rationalization.ofHom lam) Lat ↔
      ξ.IsIntegralFor P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility p (Rationalization.ofHom lam') Lat :=
  forall_congr' fun x =>
    iff_congr (rationalMap_mem_integralImage_iff_of_iso (Over.mk s) p c (ξ.1 x)) Iff.rfl

/-- Transport along an isomorphism carrying the torsion sections `w'` to `w` preserves and
reflects reduction to them. -/
theorem PrimeWeilHom0Frame.reducesTo_isoEquiv_iff
    (hlam : lam' = c.hom ≫ lam ≫ W'.map P W c.hom)
    (hi : ∀ d, (i' d).asHom ≫ Rationalization.inclusion.map c.hom =
      Rationalization.inclusion.map c.hom ≫ (i d).asHom)
    {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S)
    (ξ : PrimeWeilHom0Frame p P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility (Over.mk s) (Rationalization.ofHom lam') B i' V ψ)
    (N : ℕ) {g : ℕ} (b : Fin (2 * g) → V) (wl' : SectionTuple A' g (p ^ N))
    (wl : SectionTuple A g (p ^ N)) (hw : mapTuple c.hom wl' = wl) :
    (PrimeWeilHom0Frame.isoEquiv P W W' c compatibility p lam lam' B i i' V ψ hlam hi s
        ξ).ReducesTo P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle W.evaluation
        compatibility p (Rationalization.ofHom lam) N b wl ↔
      ξ.ReducesTo P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility p (Rationalization.ofHom lam') N b wl' := by
  subst hw
  constructor
  · intro h k
    obtain ⟨z, hz, hev⟩ := h k
    have hz' : Tate.PrimeAdic.map (Over.mk s) p c.hom
        (Tate.PrimeAdic.map (Over.mk s) p c.inv z) = z := by
      rw [← LinearMap.comp_apply, ← Tate.PrimeAdic.map_comp, c.inv_hom_id,
        Tate.PrimeAdic.map_id, LinearMap.id_apply]
    refine ⟨Tate.PrimeAdic.map (Over.mk s) p c.inv z, ?_, ?_⟩
    · apply (primeTateAlgebraIso (Over.mk s) p i i' c hi).injective
      rw [primeTateAlgebraIso_apply]
      refine Eq.trans ?_ hz
      change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] Tate.PrimeAdic.map (Over.mk s) p c.hom
          (Tate.PrimeAdic.map (Over.mk s) p c.inv z) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z
      rw [hz']
    · apply (levelIsoLinear c (Over.mk s) (p ^ N)).injective
      calc _ = Tate.PrimeAdic.evaluation A (Over.mk s) p N
              (Tate.PrimeAdic.map (Over.mk s) p c.hom
                (Tate.PrimeAdic.map (Over.mk s) p c.inv z)) := rfl
        _ = fibreTuple (mapTuple c.hom wl') s k := by
          rw [hz']
          exact hev
        _ = _ := fibreTuple_map c.hom wl' s k
  · intro h k
    obtain ⟨z, hz, hev⟩ := h k
    refine ⟨Tate.PrimeAdic.map (Over.mk s) p c.hom z, ?_, ?_⟩
    · rw [PrimeWeilHom0Frame.isoEquiv_apply, ← hz]
      rfl
    · exact (congrArg (GroupScheme.Tate.levelMap (Over.mk s) (AbelianScheme.groupHom c.hom)
        (p ^ N)) hev).trans (fibreTuple_map c.hom wl' s k).symm

/-- Existence of an integral frame at a geometric point is invariant under an isomorphism
compatible with the polarizations and the rational actions. -/
theorem hasIntegralPrimeFrame_iso_iff (hlam : lam' = c.hom ≫ lam ≫ W'.map P W c.hom)
    (hi : ∀ d, (i' d).asHom ≫ Rationalization.inclusion.map c.hom =
      Rationalization.inclusion.map c.hom ≫ (i d).asHom)
    (Lat : Submodule ℤ V) (a : HarrisGeometricPoint S) :
    HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
        W'.evaluation compatibility p (Rationalization.ofHom lam') B i' V ψ Lat a ↔
      HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
        W.evaluation compatibility p (Rationalization.ofHom lam) B i V ψ Lat a := by
  constructor
  · rintro ⟨ξ, hξ⟩
    exact ⟨PrimeWeilHom0Frame.isoEquiv P W W' c compatibility p lam lam' B i i' V ψ hlam hi
      a.hom ξ, (PrimeWeilHom0Frame.isIntegralFor_isoEquiv_iff P W W' c compatibility p lam
        lam' B i i' V ψ hlam hi a.hom ξ Lat).mpr hξ⟩
  · rintro ⟨ξ, hξ⟩
    obtain ⟨ξ', rfl⟩ := (PrimeWeilHom0Frame.isoEquiv P W W' c compatibility p lam lam' B i i'
      V ψ hlam hi a.hom).surjective ξ
    exact ⟨ξ', (PrimeWeilHom0Frame.isIntegralFor_isoEquiv_iff P W W' c compatibility p lam
      lam' B i i' V ψ hlam hi a.hom ξ' Lat).mp hξ⟩

/-- Existence of an integral frame reducing to given torsion sections is invariant under an
isomorphism compatible with the polarizations, the rational actions and the sections. -/
theorem hasIntegralPrimeFrameReducingTo_iso_iff
    (hlam : lam' = c.hom ≫ lam ≫ W'.map P W c.hom)
    (hi : ∀ d, (i' d).asHom ≫ Rationalization.inclusion.map c.hom =
      Rationalization.inclusion.map c.hom ≫ (i d).asHom)
    (Lat : Submodule ℤ V) (N : ℕ) {g : ℕ} (b : Fin (2 * g) → V)
    (wl' : SectionTuple A' g (p ^ N)) (wl : SectionTuple A g (p ^ N))
    (hw : mapTuple c.hom wl' = wl) (a : HarrisGeometricPoint S) :
    HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W'.hasDual W'.geometry
        W'.inverseBundle W'.evaluation compatibility p (Rationalization.ofHom lam') B i' V ψ
        Lat N b wl' a ↔
      HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
        W.inverseBundle W.evaluation compatibility p (Rationalization.ofHom lam) B i V ψ
        Lat N b wl a := by
  constructor
  · rintro ⟨ξ, hξ, hr⟩
    exact ⟨PrimeWeilHom0Frame.isoEquiv P W W' c compatibility p lam lam' B i i' V ψ hlam hi
      a.hom ξ, (PrimeWeilHom0Frame.isIntegralFor_isoEquiv_iff P W W' c compatibility p lam
        lam' B i i' V ψ hlam hi a.hom ξ Lat).mpr hξ,
      (PrimeWeilHom0Frame.reducesTo_isoEquiv_iff P W W' c compatibility p lam lam' B i i' V ψ
        hlam hi a.hom ξ N b wl' wl hw).mpr hr⟩
  · rintro ⟨ξ, hξ, hr⟩
    obtain ⟨ξ', rfl⟩ := (PrimeWeilHom0Frame.isoEquiv P W W' c compatibility p lam lam' B i i'
      V ψ hlam hi a.hom).surjective ξ
    exact ⟨ξ', (PrimeWeilHom0Frame.isIntegralFor_isoEquiv_iff P W W' c compatibility p lam
      lam' B i i' V ψ hlam hi a.hom ξ' Lat).mp hξ,
      (PrimeWeilHom0Frame.reducesTo_isoEquiv_iff P W W' c compatibility p lam lam' B i i' V ψ
        hlam hi a.hom ξ' N b wl' wl hw).mp hr⟩

end Frame

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
