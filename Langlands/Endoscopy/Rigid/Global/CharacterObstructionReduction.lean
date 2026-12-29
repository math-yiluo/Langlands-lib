import Langlands.Endoscopy.Rigid.Global.CharacterObstruction
import Langlands.Endoscopy.Rigid.Global.GeometricClassInflation
import Langlands.Endoscopy.Rigid.Global.GeometricNormExtension
import Langlands.Endoscopy.Rigid.Global.NormOneCokernel
import Langlands.GroupTheory.ProPCharacters

/-! # Reducing character detection to two extension criteria -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution GeometricAdeles GaloisCohomology NumberField
open Langlands.ClassFieldTheory.Global Langlands.Global.AdelicFunctoriality
open scoped NumberField

universe u

variable {F : Type u} [Field F] [NumberField F]
  (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "ρ" => AlgEquiv.restrictNormalHom (F := F) (K₁ := AlgebraicClosure F) E

omit [NumberField E] in
private theorem descendAction {D : Type*} [Monoid D] (A : Γ →* D)
    (ha : ∀ g ∈ E.fixingSubgroup, A g = 1) :
    ∃ A' : Gal(E/F) →* D, ∀ g : Γ, A' (ρ g) = A g := by
  have he (g h : Γ) (e : ρ g = ρ h) : A g = A h := by
    have hm : g⁻¹ * h ∈ E.fixingSubgroup := by
      rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
    calc
      A g = A g * A (g⁻¹ * h) := by rw [ha _ hm, mul_one]
      _ = A h := by rw [← map_mul, mul_inv_cancel_left]
  choose s hs using (AlgEquiv.restrictNormalHom_surjective (K₁ := E) (AlgebraicClosure F)
    (F := F))
  refine ⟨{ toFun := fun g => A (s g)
            map_one' := (he (s 1) 1 (by rw [hs, map_one])).trans (map_one A)
            map_mul' := fun g h =>
              (he (s (g * h)) (s g * s h) (by rw [hs, map_mul, hs, hs])).trans
                (map_mul A _ _) }, fun g => he _ _ (hs _)⟩

private theorem descendMap {L : Type u} [AddCommGroup L]
    (A : Γ →* Module.End ℤ L) (ha : ∀ g ∈ E.fixingSubgroup, A g = 1)
    (A' : Gal(E/F) →* Module.End ℤ L) (ha' : ∀ g : Γ, A' (ρ g) = A g)
    (p : Multiplicative L →* GeometricAdeles.ClassGroup F)
    (hp : ∀ g x, p (.ofAdd (A g x)) = actCl g (p (.ofAdd x))) :
    ∃ q : Multiplicative L →* IdeleClassGroup (𝓞 E) E,
      (∀ x, upClass E (q x) = p x) ∧
      ∀ g x, q (.ofAdd (A' g x)) = relativeIdeleClassAut F E g (q (.ofAdd x)) := by
  have hv (x : Multiplicative L) : ∃ z, upClass E z = p x := by
    apply exists_upClass
    intro g hg
    change actCl g (p (.ofAdd x.toAdd)) = p (.ofAdd x.toAdd)
    rw [← hp, ha g hg, Module.End.one_apply]
  choose v hv using hv
  let q : Multiplicative L →* IdeleClassGroup (𝓞 E) E :=
    { toFun := v
      map_one' := upClass_injective E (by rw [hv, map_one, map_one])
      map_mul' := fun x y => upClass_injective E (by rw [hv, map_mul, map_mul, hv, hv]) }
  have hq (x) : upClass E (q x) = p x := hv x
  refine ⟨q, hq, ?_⟩
  intro g x
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) (AlgebraicClosure F) g
  apply upClass_injective E
  rw [ha', hq, hp, ← hq]
  exact (upClass_equivariant E g _).symm

variable {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}

/-- Inflate a finite cochain whose coboundary lands in the relation lattice. -/
def CharacterLift.ofFinite (B : Gal(E/F) →* Module.End ℤ (Y ι i))
    (hB : ∀ g : Γ, B (ρ g) = actY ι i g)
    (b : Gal(E/F) → Y ι i) (d : Gal(E/F) → Gal(E/F) → X ι i)
    (hd : ∀ g h, (d g h).val = b g + B g (b h) - b (g * h)) : CharacterLift ι i where
  b := fun g => b (ρ g)
  lc := (ProP.isLocallyConstant_of_isOpen_ker ρ (by
    rw [E.restrictNormalHom_ker]
    exact E.fixingSubgroup_isOpen)).comp b
  crossed := by
    intro g h
    have he := LinearMap.mem_ker.mp (d (ρ g) (ρ h)).property
    rw [hd, hB, map_sub, map_add, present_actY] at he
    rw [map_mul]
    exact (sub_eq_zero.mp he).symm

theorem CharacterLift.boundary_ofFinite (B : Gal(E/F) →* Module.End ℤ (Y ι i))
    (hB : ∀ g : Γ, B (ρ g) = actY ι i g)
    (b : Gal(E/F) → Y ι i) (d : Gal(E/F) → Gal(E/F) → X ι i)
    (hd : ∀ g h, (d g h).val = b g + B g (b h) - b (g * h)) (g h : Γ) :
    (CharacterLift.ofFinite E B hB b d hd).boundary g h = d (ρ g) (ρ h) := by
  apply Subtype.ext
  rw [hd, hB, ← map_mul]
  rfl

private theorem testBoundary (u : fixedU ι i) (hu : ∀ l : CharacterLift ι i, l.Vanishes u)
    (B : Gal(E/F) →* Module.End ℤ (Y ι i)) (hB : ∀ g : Γ, B (ρ g) = actY ι i g)
    (q : Multiplicative (X ι i) →* IdeleClassGroup (𝓞 E) E)
    (hq : ∀ x, upClass E (q x) = classMap u.val x)
    (b : Gal(E/F) → Y ι i) (d : Gal(E/F) → Gal(E/F) → X ι i) (hb : b 1 = 0)
    (hd : ∀ g h, (d g h).val = b g + B g (b h) - b (g * h)) :
    IsClassCoboundary E (fun g h => q (.ofAdd (d g h))) := by
  obtain ⟨a, ha, he⟩ := hu (CharacterLift.ofFinite E B hB b d hd)
  apply descend_class_change E _ _ _ a ha
  · intro g h
    rw [hq, ← CharacterLift.boundary_ofFinite E B hB b d hd, he]
  · intro g
    have hd1 : d 1 g = 0 := by
      apply Subtype.ext
      rw [hd, hb, map_one, Module.End.one_apply, zero_add, one_mul, sub_self]
      rfl
    rw [hd1]
    exact map_one q
  · intro g
    have hd1 : d g 1 = 0 := by
      apply Subtype.ext
      rw [hd, hb, map_zero, add_zero, mul_one, sub_self]
      rfl
    rw [hd1]
    exact map_one q

private theorem fixedMap_equivariant (u : fixedU ι i) (g : Γ) (x : X ι i) :
    classMap u.val (.ofAdd (actX ι i g x)) = actCl g (classMap u.val (.ofAdd x)) := by
  rw [classMap_apply, fixedU_eval_action, classMap_apply, actCl_cl]

set_option maxHeartbeats 800000 in
private theorem finiteExtension (ht : LatticeNormExtensionStatement.{u})
    (hE : E.fixingSubgroup ≤ i.level.subgroup)
    (u : fixedU ι i) (hu : ∀ l : CharacterLift ι i, l.Vanishes u) :
    ∃ (A : Gal(E/F) →* Module.End ℤ (X ι i))
      (f : Multiplicative (Y ι i) →* GeometricAdeles.ClassGroup F)
      (v : Multiplicative (X ι i) →* IdeleClassGroup (𝓞 E) E),
      (∀ g : Γ, A (ρ g) = actX ι i g) ∧
      (∀ g y, f (.ofAdd (actY ι i g y)) = actCl g (f (.ofAdd y))) ∧
      ∀ x : X ι i, classMap u.val (.ofAdd x) =
        f (.ofAdd x.val) * upClass E (latticeClassNorm F E A v x) := by
  have ha (g : Γ) (hg : g ∈ E.fixingSubgroup) := actX_of_mem ι i (hE hg)
  obtain ⟨A, hA⟩ := descendAction E (actX ι i) ha
  obtain ⟨B, hB⟩ := descendAction E (actY ι i) (fun _ hg => actY_of_mem ι i (hE hg))
  obtain ⟨q, hq, hq'⟩ := descendMap E (actX ι i) ha A hA (classMap u.val)
    (fixedMap_equivariant u)
  have hi (g : Gal(E/F)) (x : X ι i) : (A g x).val = B g x.val := by
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) (AlgebraicClosure F) g
    rw [hA, hB, actX_val]
  obtain ⟨f, v, hf, hv⟩ := ht F E (X ι i) (Y ι i) A B (X ι i).subtype Subtype.val_injective
    hi q hq' (testBoundary E u hu B hB q hq)
  refine ⟨A, (upClass E).comp f, v, hA, ?_, ?_⟩
  · intro g y
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← hB, hf]
    exact upClass_equivariant E g _
  · intro x
    rw [← hq, hv, map_mul, MonoidHom.comp_apply]
    rfl

/-- The finite lattice criterion and norm approximation together detect the
obstruction to equivariant extension on a permutation resolution. -/
theorem characterObstruction_of_extension (ht : LatticeNormExtensionStatement.{u})
    (hn : GeometricNormExtensionStatement.{u}) : CharacterObstructionStatement.{u} := by
  intro F _ _ ι i u hu
  apply (fixedC_eq_one_iff_extension u).mpr
  have h₀ : i.field.fixingSubgroup ≤ i.level.subgroup :=
    (fixingSubgroup_fixedField_openNormalSubgroup i.level.subgroup).le
  refine hn F (X ι i) (Y ι i) (actX ι i) (actY ι i) (X ι i).subtype Subtype.val_injective
    (actX_val ι i) ⟨Nat.card (M ι i), Nat.card_pos, fun y => ⟨timesCard ι i y, rfl⟩⟩
    i.field (fun _ hg => ⟨actX_of_mem ι i (h₀ hg), actY_of_mem ι i (h₀ hg)⟩)
    (classMap u.val) (fixedMap_equivariant u) ?_
  intro E _ _ hE
  exact finiteExtension E ht ((IntermediateField.fixingSubgroup_le hE).trans h₀) u hu

end Langlands.Endoscopy.Rigid.Global.LevelFirst
