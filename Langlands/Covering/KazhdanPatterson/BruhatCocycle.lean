import Langlands.Covering.KazhdanPatterson.BruhatSection
import Langlands.Covering.KazhdanPatterson.Pullback

/-! # Bruhat factor cocycles and change of section -/

namespace Langlands.GroupExtensionPushout.Section

attribute [local instance] trivialCoefficientAction

universe u v

variable {G A : Type u} {W : Type v} [Group G] [CommGroup A] [Group W]
  {q : W →* G}

private theorem conjugateKernel_eq (hq : q.ker ≤ Subgroup.center W) (x : W) (n : q.ker) :
    conjugateKernel q x n = n := by
  apply Subtype.ext
  change x * (n : W) * x⁻¹ = n
  rw [Subgroup.mem_center_iff.mp (hq n.property) x, mul_inv_cancel_right]

/-- The pushed-out cocycle of a section of a central extension. -/
def centralCocycle (s : Section q) (ρ : q.ker →* A) (hq : q.ker ≤ Subgroup.center W) :
    CentralTwoCocycle G A :=
  s.cocycle ρ fun x n => congrArg ρ (conjugateKernel_eq hq x n)

@[simp]
theorem centralCocycle_apply (s : Section q) (ρ : q.ker →* A) (hq : q.ker ≤ Subgroup.center W)
    (g h : G) : s.centralCocycle ρ hq (g, h) = ρ (s.factorKernel g h) := rfl

/-- The explicit cochain comparing two normalized sections of the same central extension. -/
theorem centralCocycle_changeSection (s t : Section q) (ρ : q.ker →* A)
    (hq : q.ker ≤ Subgroup.center W) (g h : G) :
    s.centralCocycle ρ hq (g, h) * ρ (t.kernelPart (s (g * h))) =
      ρ (t.kernelPart (s g)) * ρ (t.kernelPart (s h)) * t.centralCocycle ρ hq (g, h) := by
  have hfactor : s.factorKernel g h * t.kernelPart (s (g * h)) =
      t.kernelPart (s g * s h) := by
    apply Subtype.ext
    change (s g * s h * (s (g * h))⁻¹) *
        (s (g * h) * (t (q (s (g * h))))⁻¹) =
      s g * s h * (t (q (s g * s h)))⁻¹
    simp only [map_mul, s.map_apply]
    group
  simp only [centralCocycle_apply]
  rw [← map_mul, hfactor, t.kernelPart_mul, conjugateKernel_eq hq, map_mul, map_mul,
    s.map_apply, s.map_apply]

end Langlands.GroupExtensionPushout.Section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GroupExtensionPushout (Section)

attribute [local instance] trivialCoefficientAction

universe u v

variable {n r : ℕ} {F A : Type u} {W : Type v} [Field F] [CommGroup A] [Group W]

namespace BruhatLiftData

variable {q : W →* SpecialLinearGroup (Fin n) F} (L : BruhatLiftData q)

@[simp]
theorem sectionMap_unipotent (a : slUpperUnipotent n F) : L.sectionMap a.val = L.unipotent a := by
  let b : BruhatFactors a.val := ⟨a, ⟨1, isSpecialLinearMonomial_one⟩, 1, by simp⟩
  simp [L.sectionMap_eq b, b, L.monomial_one]

@[simp]
theorem sectionMap_monomial (m : {g : SpecialLinearGroup (Fin n) F // IsSpecialLinearMonomial g}) :
    L.sectionMap m.val = L.monomial m := by
  let b : BruhatFactors m.val := ⟨1, m, 1, by simp⟩
  simp [L.sectionMap_eq b, b]

/-- The normalized central cocycle of the Bruhat section, with its kernel mapped to `A`. -/
noncomputable def factorCocycle (ρ : q.ker →* A) (hq : q.ker ≤ Subgroup.center W) :
    CentralTwoCocycle (SpecialLinearGroup (Fin n) F) A :=
  L.sectionMap.centralCocycle ρ hq

end BruhatLiftData

variable {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (s t : Section q) (ρ : q.ker →* A) (hq : q.ker ≤ Subgroup.center W)
  (b : Fˣ →* Fˣ →* A) (e : ℤ)

/-- Push out the central extension, pull back along the determinant embedding and twist. -/
noncomputable def twistedSectionCocycle : CentralTwoCocycle (GeneralLinear r F) A :=
  twistedPullbackCocycle (s.centralCocycle ρ hq) b e

/-- The explicit cochain map between determinant-twisted cocycles from two sections. -/
noncomputable def twistedSectionMapData :
    NormalizedTwoCocycle.MapData (twistedSectionCocycle s ρ hq b e)
      (twistedSectionCocycle t ρ hq b e) (MonoidHom.id A) (MonoidHom.id (GeneralLinear r F)) where
  cochain g := ρ (t.kernelPart (s (determinantEmbedding g)))
  equivariant _ _ := rfl
  compatible g h := by
    let x := determinantEmbedding g
    let y := determinantEmbedding h
    let d := determinantTwist b e (g, h)
    change (s.centralCocycle ρ hq (x, y) * d) * ρ (t.kernelPart (s (determinantEmbedding (g * h)))) =
      (ρ (t.kernelPart (s x)) * ρ (t.kernelPart (s y))) * (t.centralCocycle ρ hq (x, y) * d)
    rw [show determinantEmbedding (g * h) = x * y from map_mul determinantEmbedding g h,
      mul_right_comm (s.centralCocycle ρ hq (x, y)) d, s.centralCocycle_changeSection t ρ hq,
      mul_assoc (ρ (t.kernelPart (s x)) * ρ (t.kernelPart (s y)))]

/-- Section changes give an equivalence of the twisted extensions over identity maps. -/
noncomputable def twistedSectionEquiv :
    (twistedSectionCocycle s ρ hq b e).Extension ≃* (twistedSectionCocycle t ρ hq b e).Extension :=
  (twistedSectionMapData s t ρ hq b e).toMulEquiv Function.bijective_id Function.bijective_id

@[simp]
theorem twistedSectionEquiv_right (x : (twistedSectionCocycle s ρ hq b e).Extension) :
    (twistedSectionEquiv s t ρ hq b e x).right = x.right := rfl

@[simp]
theorem twistedSectionEquiv_inl (a : A) :
    twistedSectionEquiv s t ρ hq b e
        (NormalizedTwoCocycle.Extension.inl (twistedSectionCocycle s ρ hq b e) a) =
      NormalizedTwoCocycle.Extension.inl (twistedSectionCocycle t ρ hq b e) a :=
  (twistedSectionMapData s t ρ hq b e).toMonoidHom_inl a

end Langlands.KazhdanPatterson
