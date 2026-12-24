import Langlands.Endoscopy.Rigid.Global.GlobalSection

/-! # Splittings and the image of global rigid restriction

A section description of the obstruction in §3.6 of Kaletha, *Global rigid
inner forms*. The coefficient group need not be abelian.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GlobalSection

open Galois TwistedConjugacy StableOrbit

universe u w

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  {E : PExtension ι} (a : GlobalSection E) {G : Type w} [Group G]
  [MulDistribMulAction Gal(AlgebraicClosure F/F) G] {Z : Subgroup G}

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- A locally constant cochain whose defect is the image of the factor set. -/
def IsSplitting (φ : InvariantHom ι Z) (b : Γ → G) : Prop :=
  IsLocallyConstant b ∧ ∀ σ τ, φ.val (a.factorSet.val (σ, τ)) * b (σ * τ) = b σ * σ • b τ

theorem IsSplitting.one {a : GlobalSection E} {φ : InvariantHom ι Z} {b : Γ → G}
    (hb : a.IsSplitting φ b) : b 1 = 1 := by
  have h := hb.2 1 1
  rw [a.factorSet.val.normalized, map_one, one_mul (1 : Γ), one_smul] at h
  exact mul_right_cancel h.symm

theorem evaluate (z : RigidCocycle E G Z) (x : E.carrier) :
    restrictCocycle E z (a.coord x) * z.val.val (a.s (E.proj x)) = z.val.val x := by
  have h := congrArg z.val.val (a.decompose x)
  rw [z.val.property, E.smul_def, E.proj_incl, one_smul] at h
  exact h

variable (hZ : Z ≤ Subgroup.center G)

theorem isSplitting_eval (z : RigidCocycle E G Z) :
    a.IsSplitting (restriction E hZ (RigidH1.mk E z)) (z.val.val ∘ a.s) := by
  refine ⟨z.property.1.comp_continuous a.continuous, fun σ τ => ?_⟩
  have h := a.evaluate z (a.s σ * a.s τ)
  rw [map_mul, a.proj, a.proj, z.val.property, E.smul_def, a.proj] at h
  exact h

/-- Extend a central band homomorphism by a splitting of its factor set. -/
def sectionCocycle (φ : InvariantHom ι Z) (b : Γ → G) (hb : a.IsSplitting φ b) :
    RigidCocycle E G Z :=
  ⟨⟨fun x => φ.val (a.coord x) * b (E.proj x), fun x y => by
    change φ.val (a.coord (x * y)) * b (E.proj (x * y)) =
      φ.val (a.coord x) * b (E.proj x) * (E.proj x • (φ.val (a.coord y) * b (E.proj y)))
    have hc := Subgroup.mem_center_iff.mp (hZ (φ.property.2.1 (E.proj x • a.coord y)))
      (b (E.proj x))
    rw [a.coord_mul, map_mul, map_mul, map_mul, mul_assoc, hb.2, smul_mul',
      ← φ.property.2.2, mul_assoc, mul_assoc, ← mul_assoc (b _), hc, mul_assoc]⟩,
   (φ.property.1.comp_continuous a.continuous_coord).mul
     (hb.1.comp_continuous E.proj.continuous), fun p => by
     change φ.val (a.coord (E.incl p)) * b (E.proj (E.incl p)) ∈ Z
     rw [a.coord_incl, E.proj_incl, hb.one, mul_one]
     exact φ.property.2.1 p⟩

theorem restriction_sectionCocycle (φ : InvariantHom ι Z) (b : Γ → G) (hb : a.IsSplitting φ b) :
    restriction E hZ (RigidH1.mk E (a.sectionCocycle hZ φ b hb)) = φ := by
  apply Subtype.ext
  ext p
  change φ.val (a.coord (E.incl p)) * b (E.proj (E.incl p)) = φ.val p
  rw [a.coord_incl, E.proj_incl, hb.one, mul_one]

theorem sectionCocycle_eval (z : RigidCocycle E G Z) :
    a.sectionCocycle hZ _ _ (a.isSplitting_eval hZ z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  exact funext (a.evaluate z)

theorem eval_sectionCocycle (φ : InvariantHom ι Z) (b : Γ → G) (hb : a.IsSplitting φ b) :
    (a.sectionCocycle hZ φ b hb).val.val ∘ a.s = b := by
  funext σ
  have h : a.coord (a.s σ) = 1 := by
    apply E.injective_incl
    rw [a.incl_coord, a.proj, mul_inv_cancel, map_one]
  change φ.val (a.coord (a.s σ)) * b (E.proj (a.s σ)) = b σ
  rw [h, map_one, one_mul, a.proj]

/-- The exact image criterion on the pointed set before any further quotient. -/
theorem mem_range_restriction_iff (φ : InvariantHom ι Z) :
    φ ∈ Set.range (restriction E hZ) ↔ ∃ b, a.IsSplitting φ b := by
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | _ z => exact ⟨_, a.isSplitting_eval hZ z⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, a.restriction_sectionCocycle hZ φ b hb⟩

end Langlands.Endoscopy.Rigid.Global.GlobalSection
