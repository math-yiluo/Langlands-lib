import Langlands.GroupTheory.CocycleSplittingAbelianization

/-! # The universal crossed homomorphism of a cocycle extension -/

noncomputable section

universe u

namespace Langlands.NormalizedTwoCocycle.SplittingModule

set_option backward.isDefEq.respectTransparency false
attribute [-instance] ULift.module

variable {G A : Type u} [Group G] [Fintype G] [CommGroup A] [MulDistribMulAction G A]
    (c : NormalizedTwoCocycle G A)

attribute [local instance] abelianizationCoefficientModule

/-- The element of the splitting module associated with an extension element,
prior to passing to coinvariants. -/
def symbol (x : c.Extension) : splitting c :=
  ((Additive.ofMul x.left, augmentationCocycle x.right) : Carrier (G := G) (A := A))

@[simp] lemma symbol_one : symbol c 1 = 0 := by
  apply Prod.ext
  · rfl
  · exact augmentationCocycle_one

lemma symbol_mul (x y : c.Extension) :
    symbol c (x * y) = symbol c x + (splitting c).ρ x.right (symbol c y) := by
  apply Prod.ext
  · change Additive.ofMul x.left + coefficientAction x.right (Additive.ofMul y.left) +
        Additive.ofMul (c (x.right, y.right)) =
      Additive.ofMul x.left + (coefficientAction x.right (Additive.ofMul y.left) +
        twist c x.right (augmentationCocycle y.right).val)
    rw [twist_augmentationCocycle, add_assoc]
  · exact (eq_sub_iff_add_eq'.mp (augmentationCocycle_action x.right y.right)).symm

/-- The symbols generate the splitting module over the integers. -/
lemma symbol_expansion (v : splitting c) :
    v = symbol c (Extension.inl c v.1.toMul) +
      ∑ g : G, v.2.val g • symbol c (Extension.sectionMap c g⁻¹) := by
  change Carrier (G := G) (A := A) at v
  change v = (v.1, augmentationCocycle (1 : G)) +
    ∑ g : G, v.2.val g • ((0, augmentationCocycle g⁻¹) : Carrier (G := G) (A := A))
  rw [augmentationCocycle_one]
  apply Prod.ext
  · change v.1 = v.1 + LinearMap.fst Scalars.{u} (Additive A) (Ideal G)
      (∑ g : G, v.2.val g • ((0, augmentationCocycle g⁻¹) : Carrier (G := G) (A := A)))
    simp
  · change v.2 = 0 + LinearMap.snd Scalars.{u} (Additive A) (Ideal G)
      (∑ g : G, v.2.val g • ((0, augmentationCocycle g⁻¹) : Carrier (G := G) (A := A)))
    rw [map_sum]
    simp only [map_smul, LinearMap.snd_apply, zero_add, augmentationCocycle_sum]

attribute [-instance] ULift.smulLeft ULift.distribSMul ULift.distribMulAction
    ULift.smulZeroClass ULift.mulAction ULift.smulWithZero ULift.mulActionWithZero

variable {B : Type u} [AddCommGroup B] [Module Scalars.{u} B]

lemma symbol_ext {f h : splitting c →ₗ[Scalars.{u}] B}
    (he : ∀ x, f (symbol c x) = h (symbol c x)) : f = h := by
  apply LinearMap.ext
  intro v
  rw [symbol_expansion c v]
  simp only [map_add, map_sum, map_smul, he]

/-- A crossed homomorphism on the extension extends uniquely to a linear map
on the splitting module. Equivariance follows from the crossed identity. -/
theorem existsUnique_symbol_lift (act : G → B →ₗ[Scalars.{u}] B) (ha : act 1 = LinearMap.id)
    (z : c.Extension → B) (hz : ∀ x y, z (x * y) = z x + act x.right (z y)) :
    ∃! f : splitting c →ₗ[Scalars.{u}] B, (∀ x, f (symbol c x) = z x) ∧
      ∀ g v, f ((splitting c).ρ g v) = act g (f v) := by
  have hz₁ : z 1 = 0 := by
    have h := hz 1 1
    rw [one_mul, Extension.one_right, ha, LinearMap.id_apply] at h
    exact (add_left_cancel (show z 1 + z 1 = z 1 + 0 by rw [← h, add_zero]))
  let a : Additive A →+ B :=
    { toFun := fun t => z (Extension.inl c t.toMul)
      map_zero' := by change z (Extension.inl c 1) = 0; rw [map_one, hz₁]
      map_add' := by
        intro t u
        change z (Extension.inl c (t.toMul * u.toMul)) = _
        rw [map_mul, hz, Extension.inl_right, ha, LinearMap.id_apply] }
  let a' : Additive A →ₗ[Scalars.{u}] B :=
    { toFun := a
      map_add' := a.map_add
      map_smul' := fun r v => map_intCast_smul a Scalars.{u} Scalars.{u} r.down v }
  let b : (G → Scalars.{u}) →ₗ[Scalars.{u}] B :=
    { toFun := fun v => ∑ g : G, v g • z (Extension.sectionMap c g⁻¹)
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
  have hb (g : G) : b (delta G g) = z (Extension.sectionMap c g⁻¹) := by
    classical
    change (∑ i, delta G g i • z (Extension.sectionMap c i⁻¹)) = _
    rw [Finset.sum_eq_single g]
    · rw [delta, Pi.single_eq_same, one_smul]
    · intro i _ hi
      rw [delta, Pi.single_eq_of_ne hi, zero_smul]
    · simp
  let f : splitting c →ₗ[Scalars.{u}] B :=
    a'.comp (LinearMap.fst _ (Additive A) (Ideal G)) +
      b.comp ((coordinateSum G).ker.subtype.comp (LinearMap.snd _ _ _))
  have hf (x : c.Extension) : f (symbol c x) = z x := by
    change z (Extension.inl c x.left) + b (augmentationCocycle x.right).val = z x
    have h := hz (Extension.inl c x.left) (Extension.sectionMap c x.right)
    rw [Extension.inl_mul_sectionMap, Extension.inl_right, ha, LinearMap.id_apply] at h
    rw [augmentationCocycle_val, map_sub, hb, hb, inv_inv, inv_one,
      show Extension.sectionMap c 1 = 1 from rfl, hz₁, sub_zero]
    exact h.symm
  refine ⟨f, ⟨hf, ?_⟩, fun l hl => symbol_ext c (fun x => (hl.1 x).trans (hf x).symm)⟩
  intro g v
  suffices h : f.comp ((splitting c).ρ g) = (act g).comp f from LinearMap.congr_fun h v
  apply symbol_ext c
  intro y
  change f ((splitting c).ρ g (symbol c y)) = act g (f (symbol c y))
  have h := hf (Extension.sectionMap c g * y)
  rw [symbol_mul, map_add, hf, hz, Extension.sectionMap_right] at h
  rw [hf]
  exact add_left_cancel h

end Langlands.NormalizedTwoCocycle.SplittingModule
