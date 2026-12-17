import Langlands.Geometry.ProEtaleKummer

/-! # Exactness and finite projections of the pro-étale Kummer sequence -/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.ProEt

universe u

namespace Langlands.Geometry

namespace ProEtaleKummer

variable (X : Scheme.{u}) (ℓ : ℕ)

/-- The projection to the unit at level `n`. -/
abbrev unitProj (n : ℕ) : limit (units X ℓ) ⟶ gmSheaf X :=
  limit.π (units X ℓ) (op n)

/-- The projection to the subgroup of `ℓ ^ n`-th roots of unity. -/
abbrev rootProj (n : ℕ) : limit (rootsOfUnityTower X ℓ) ⟶ kernel ((ℓ ^ n) • 𝟙 (gmSheaf X)) :=
  limit.π (rootsOfUnityTower X ℓ) (op n)

lemma step (n : ℕ) : unitProj X ℓ (n + 1) ≫ (ℓ • 𝟙 (gmSheaf X)) = unitProj X ℓ n := by
  have h := limit.w (units X ℓ) (homOfLE (Nat.le_succ n)).op
  rw [units_map] at h
  exact h

lemma level (n : ℕ) : unitProj X ℓ n ≫ ((ℓ ^ n) • 𝟙 (gmSheaf X)) = unitProj X ℓ 0 := by
  induction n with
  | zero => rw [pow_zero, one_smul, Category.comp_id]
  | succ n ih =>
    rw [← ih, ← step X ℓ n, pow_succ]
    simp only [Preadditive.comp_nsmul, Category.comp_id, smul_smul]

lemma proj (n : ℕ) :
    limMap (inclusion X ℓ) ≫ unitProj X ℓ n =
      rootProj X ℓ n ≫ kernel.ι ((ℓ ^ n) • 𝟙 (gmSheaf X)) :=
  limMap_π (inclusion X ℓ) (op n)

variable {W : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}}

/-- Lift each component through the finite Kummer kernel. -/
def component (a : W ⟶ limit (units X ℓ)) (ha : a ≫ unitProj X ℓ 0 = 0) (n : ℕ) :
    W ⟶ kernel ((ℓ ^ n) • 𝟙 (gmSheaf X)) :=
  kernel.lift _ (a ≫ unitProj X ℓ n) (by rw [Category.assoc, level, ha])

@[reassoc]
lemma component_ι (a : W ⟶ limit (units X ℓ)) (ha : a ≫ unitProj X ℓ 0 = 0) (n : ℕ) :
    component X ℓ a ha n ≫ kernel.ι ((ℓ ^ n) • 𝟙 (gmSheaf X)) = a ≫ unitProj X ℓ n :=
  kernel.lift_ι _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The kernel lifts are compatible because the root transitions restrict the power maps. -/
def liftCone (a : W ⟶ limit (units X ℓ)) (ha : a ≫ unitProj X ℓ 0 = 0) :
    Cone (rootsOfUnityTower X ℓ) where
  pt := W
  π := NatTrans.ofOpSequence (fun n => component X ℓ a ha n) (by
    intro n
    rw [rootsOfUnityTower_map]
    refine (Category.id_comp (component X ℓ a ha n)).trans ?_
    change component X ℓ a ha n = component X ℓ a ha (n + 1) ≫ rootsOfUnityTransition X (ℓ ^ n) ℓ
    apply (cancel_mono (kernel.ι ((ℓ ^ n) • 𝟙 (gmSheaf X)))).mp
    rw [Category.assoc, rootsOfUnityTransition_ι, component_ι]
    change a ≫ unitProj X ℓ n = component X ℓ a ha (n + 1) ≫
      kernel.ι ((ℓ ^ (n + 1)) • 𝟙 (gmSheaf X)) ≫ (ℓ • 𝟙 (gmSheaf X))
    rw [component_ι_assoc, step])

set_option backward.isDefEq.respectTransparency false in
/-- The inverse limit of the roots represents the kernel of projection to level zero. -/
def kernelLimit : IsLimit (KernelFork.ofι (sequence X ℓ).f (sequence X ℓ).zero) := by
  refine KernelFork.IsLimit.ofι _ _ (fun a ha => limit.lift _ (liftCone X ℓ a ha)) ?_ ?_
  · intro W a ha
    apply limit.hom_ext
    rintro ⟨n⟩
    change (limit.lift _ (liftCone X ℓ a ha) ≫ limMap (inclusion X ℓ)) ≫ unitProj X ℓ n =
      a ≫ unitProj X ℓ n
    rw [Category.assoc, proj, ← Category.assoc, rootProj, limit.lift_π]
    exact component_ι X ℓ a ha n
  · intro W a ha b hb
    apply limit.hom_ext
    rintro ⟨n⟩
    rw [limit.lift_π]
    apply (cancel_mono (kernel.ι ((ℓ ^ n) • 𝟙 (gmSheaf X)))).mp
    change (b ≫ rootProj X ℓ n) ≫ _ = component X ℓ a ha n ≫ _
    change b ≫ limMap (inclusion X ℓ) = a at hb
    rw [Category.assoc, ← proj, ← Category.assoc, hb, component_ι]

lemma epi (hℓ : 0 < ℓ) (hX : IsUnit (ℓ : Γ(X, ⊤))) : Epi (unitProj X ℓ 0) := by
  apply epi_π_app_zero_of_epi_addCommGrpCat (limit.isLimit (units X ℓ))
  intro n
  rw [units_map]
  exact (ProEtale.cartierProKummer_exact X ℓ hℓ hX).epi_g

lemma shortExact (hℓ : 0 < ℓ) (hX : IsUnit (ℓ : Γ(X, ⊤))) : (sequence X ℓ).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelLimit X ℓ))
    (mono_of_isLimit_fork (kernelLimit X ℓ)) (epi X ℓ hℓ hX)

end ProEtaleKummer

open ProEtaleKummer

/-- Short exactness of the compatible Kummer sequence and its maps to the finite levels. -/
theorem proEtaleKummer : ProEtaleKummerStatement.{u} := by
  intro X ℓ hℓ hX
  exact ⟨shortExact X ℓ hℓ hX, fun n => ⟨proj X ℓ n, level X ℓ n⟩⟩

end Langlands.Geometry
