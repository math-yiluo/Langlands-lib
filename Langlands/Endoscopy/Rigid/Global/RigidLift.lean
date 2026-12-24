import Langlands.Endoscopy.Rigid.Global.RigidBoundary
import Langlands.Endoscopy.Rigid.Global.CanonicalGerbe
import Langlands.Endoscopy.Rigid.Global.ThetaSurjectivityStatement

/-! # Rigid lifts of specified Galois cocycles

Kaletha, *Global rigid inner forms*, §3.6, Lemma 3.6.1 and §4.3.
A central quotient allows us to require equality with the chosen Galois
cocycle on the nose. The arithmetic input is surjectivity of evaluation
on the finite kernel.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CentralQuotient

open Galois TwistedConjugacy StableOrbit

universe u v w t

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  {A : Type v} [CommGroup A] [MulDistribMulAction Gal(AlgebraicClosure F/F) A]
  {G : Type w} [Group G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]
  {Q : Type t} [Group Q] [MulDistribMulAction Gal(AlgebraicClosure F/F) Q]
  (D : CentralQuotient Gal(AlgebraicClosure F/F) A G Q) (E : PExtension ι)

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Rigid cocycles with prescribed image as a cocycle in the quotient. -/
abbrev RigidLift (c : Cocycle Γ Q) :=
  {z : RigidCocycle E G D.incl.range // ∀ e, D.proj (z.val.val e) = c.val (E.proj e)}

theorem RigidLift.quotient_eq {c : Cocycle Γ Q} (z : D.RigidLift E c) :
    quotientCocycle E D.proj D.kills D.proj_smul z.val = c := by
  apply Subtype.ext
  funext σ
  obtain ⟨e, rfl⟩ := E.surjective_proj σ
  rw [quotientCocycle_proj, z.property]

/-- Lift the conjugating element and use it to adjust the representative
while retaining the rigid class. -/
theorem exists_representative (x : RigidH1 E G D.incl.range) (c : Cocycle Γ Q)
    (hx : (toQuotientH1 E D.proj D.kills D.proj_smul x).val = Quotient.mk _ c) :
    ∃ z : D.RigidLift E c, RigidH1.mk E z.val = x := by
  induction x using Quotient.inductionOn with
  | _ z =>
    change Quotient.mk (cohomologySetoid Γ Q)
      (quotientCocycle E D.proj D.kills D.proj_smul z) = Quotient.mk _ c at hx
    obtain ⟨a, ha⟩ := Quotient.exact hx
    obtain ⟨g, rfl⟩ := D.surjective a
    let b : Cocycle E.carrier G := ⟨fun e => g⁻¹ * z.val.val e * e • g, fun e d => by
      dsimp only
      rw [z.val.property, mul_smul, smul_mul', smul_mul', smul_inv']
      group⟩
    have h (e : E.carrier) : D.proj (b.val e) = c.val (E.proj e) := by
      change D.proj (g⁻¹ * z.val.val e * e • g) = _
      rw [ha, quotientCocycle_proj, E.smul_def, map_mul, map_mul, map_inv, D.proj_smul]
    have hb : IsRigidCocycle E G D.incl.range b := by
      refine ⟨((IsLocallyConstant.const g⁻¹).mul z.property.1).mul
        ((D.smooth g).comp_continuous E.proj.continuous), fun p => ?_⟩
      rw [D.exact, MonoidHom.mem_ker, h, E.proj_incl, cocycle_one]
    exact ⟨⟨⟨b, hb⟩, h⟩, Eq.symm (Quotient.sound ⟨g, fun _ => rfl⟩)⟩

theorem nonempty_rigidLift_iff (c : Cocycle Γ Q) (hc : IsLocallyConstant c.val) :
    Nonempty (D.RigidLift E c) ↔ D.boundary (LocalDuality.lcClass c hc) ∈ Set.range (D.theta E) := by
  rw [← D.mem_range_toQuotientH1_iff]
  constructor
  · rintro ⟨z⟩
    refine ⟨RigidH1.mk E z.val, Subtype.ext ?_⟩
    rw [toQuotientH1_mk, RigidLift.quotient_eq D E z]
    rfl
  · rintro ⟨x, hx⟩
    exact (D.exists_representative E x c (congrArg Subtype.val hx)).nonempty

omit [NumberField F] in
include D in
theorem smooth_kernel (a : A) : IsLocallyConstant fun σ : Γ => σ • a := by
  refine IsLocallyConstant.desc _ D.incl ?_ D.injective
  simpa only [Function.comp_def, D.incl_smul] using D.smooth (D.incl a)

variable [Finite A] {S : Tower F} (ht : ThetaSurjectivityStatement.{u,v}) (hS : S.Admissible ι)
  (hE : E.toClass.FiniteCondition)

include ht hS hE in
/-- Lemma 3.6.1, deduced for a central quotient of smooth groups with finite
kernel from the finite-coefficient evaluation theorem. -/
theorem surjective_of_finiteCondition :
    Function.Surjective (toQuotientH1 E D.proj D.kills D.proj_smul) :=
  D.toQuotientH1_surjective E (ht F ι S hS E hE A D.smooth_kernel)

include ht hS hE in
theorem nonempty_rigidLift (c : Cocycle Γ Q) (hc : IsLocallyConstant c.val) :
    Nonempty (D.RigidLift E c) := by
  obtain ⟨x, hx⟩ := D.surjective_of_finiteCondition E ht hS hE (LocalDuality.lcClass c hc)
  exact (D.exists_representative E x c (congrArg Subtype.val hx)).nonempty

/-- Choose a single global rigid cocycle over a given Galois cocycle for
the canonical gerbe. -/
def canonicalGerbeLift (hc : CanonicalClassStatement.{u}) (c : Cocycle Γ Q)
    (hl : IsLocallyConstant c.val) : D.RigidLift (canonicalGerbe hc hS) c :=
  (D.nonempty_rigidLift (canonicalGerbe hc hS) ht hS (by
    rw [PExtension.represents_iff.mp (canonicalGerbe_represents hc hS)]
    exact (canonicalClass_spec hc hS).finite) c hl).some

end Langlands.Endoscopy.Rigid.Global.CentralQuotient
