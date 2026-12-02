import Langlands.GroupTheory.ExtensionBaerSum
import Langlands.GroupTheory.ExtensionCentralPushout

/-! # Maps between pullbacks, central pushouts and Baer sums of group extensions

A homomorphism of group extensions is a homomorphism of the middle groups that restricts to a
given homomorphism of the kernels and covers a given homomorphism of the quotients. This file
constructs the maps that such homomorphisms induce on fiber products, on pushouts of central
extensions along maps into centres, and on Baer sums of central extensions. -/

namespace Langlands.GroupTheory

section PullbackMap

variable {E D B E' D' B' : Type*} [Group E] [Group D] [Group B] [Group E'] [Group D'] [Group B']
variable (p : E →* B) (f : D →* B) (p' : E' →* B') (f' : D' →* B')
  (u : E →* E') (v : D →* D') (β : B →* B')
  (hp : ∀ e, p' (u e) = β (p e)) (hf : ∀ d, f' (v d) = β (f d))

/-- The map `(e, d) ↦ (u e, v d)` of fiber products induced by homomorphisms `u`, `v` that cover
a homomorphism `β` of the bases. -/
def pullbackMap : Pullback p f →* Pullback p' f' :=
  pullbackLift p' f' (u.comp (pullbackFst p f)) (v.comp (pullbackSnd p f))
    (MonoidHom.ext fun z => by
      change p' (u z.1.1) = f' (v z.1.2)
      rw [hp, hf]
      exact congrArg β z.property)

@[simp] theorem pullbackMap_val (z : Pullback p f) :
    (pullbackMap p f p' f' u v β hp hf z).val = (u z.val.1, v z.val.2) :=
  rfl

@[simp] theorem pullbackFst_pullbackMap (z : Pullback p f) :
    pullbackFst p' f' (pullbackMap p f p' f' u v β hp hf z) = u (pullbackFst p f z) :=
  rfl

@[simp] theorem pullbackSnd_pullbackMap (z : Pullback p f) :
    pullbackSnd p' f' (pullbackMap p f p' f' u v β hp hf z) = v (pullbackSnd p f z) :=
  rfl

variable {A A' : Type*} [Group A] [Group A'] in
/-- The map of pullback extensions restricts to the original map `α` of the kernels. -/
theorem pullbackMap_inl (S : GroupExtension A E B) (S' : GroupExtension A' E' B')
    (α : A →* A') (hproj : ∀ e, S'.rightHom (u e) = β (S.rightHom e))
    (hinl : ∀ a, u (S.inl a) = S'.inl (α a)) (a : A) :
    pullbackMap S.rightHom f S'.rightHom f' u v β hproj hf ((pullbackExtension S f).inl a) =
      (pullbackExtension S' f').inl (α a) :=
  Subtype.ext (Prod.ext (hinl a) (map_one v))

include hf in
/-- The map `v` carries the kernel of `f` into the kernel of `f'`. -/
theorem pullbackMap_mem_ker (d : f.ker) : v d ∈ f'.ker := by
  rw [MonoidHom.mem_ker, hf, show f (d : D) = 1 from d.property, map_one]

/-- The map of fiber products carries the point `(1, d)`, for `d` in the kernel of `f`, to the
point `(1, v d)`. -/
theorem pullbackMap_kerLift (d : f.ker) :
    pullbackMap p f p' f' u v β hp hf (pullbackKerLift p f d) =
      pullbackKerLift p' f' ⟨v d, pullbackMap_mem_ker f f' v β hf d⟩ :=
  Subtype.ext (Prod.ext (map_one u) rfl)

end PullbackMap

section CentralPushoutMap

variable {A E B D A' E' B' D' : Type*} [Group A] [Group E] [Group B] [Group D]
  [Group A'] [Group E'] [Group B'] [Group D']
variable (S : GroupExtension A E B) (hS : S.inl.range ≤ Subgroup.center E)
  (j : A →* Subgroup.center D)
  (S' : GroupExtension A' E' B') (hS' : S'.inl.range ≤ Subgroup.center E')
  (j' : A' →* Subgroup.center D')
  (f : E →* E') (α : A →* A') (γ : D →* D')
  (hf : ∀ a, f (S.inl a) = S'.inl (α a)) (hγ : ∀ a, γ (j a : D) = (j' (α a) : D'))

/-- The map of central pushouts induced by a homomorphism `f` of the middle groups that restricts
to `α` on the kernels and a homomorphism `γ` of the new kernels compatible with `α`. -/
def centralPushoutMap : CentralPushout S hS j →* CentralPushout S' hS' j' :=
  centralPushoutLift S hS j ((centralPushoutInl S' hS' j').comp γ)
    ((centralPushoutFromOld S' hS' j').comp f)
    (fun d e => centralPushout_commute S' hS' j' (γ d) (f e))
    (MonoidHom.ext fun a => by
      change centralPushoutInl S' hS' j' (γ (j a : D)) =
        centralPushoutFromOld S' hS' j' (f (S.inl a))
      rw [hγ, hf]
      exact DFunLike.congr_fun (centralPushout_agree S' hS' j') (α a))

@[simp] theorem centralPushoutMap_quotient (z : D × E) :
    centralPushoutMap S hS j S' hS' j' f α γ hf hγ (centralPushoutQuotient S hS j z) =
      centralPushoutInl S' hS' j' (γ z.1) * centralPushoutFromOld S' hS' j' (f z.2) :=
  rfl

@[simp] theorem centralPushoutMap_inl (d : D) :
    centralPushoutMap S hS j S' hS' j' f α γ hf hγ (centralPushoutInl S hS j d) =
      centralPushoutInl S' hS' j' (γ d) := by
  change centralPushoutInl S' hS' j' (γ d) * centralPushoutFromOld S' hS' j' (f 1) = _
  rw [map_one, map_one, mul_one]

@[simp] theorem centralPushoutMap_fromOld (e : E) :
    centralPushoutMap S hS j S' hS' j' f α γ hf hγ (centralPushoutFromOld S hS j e) =
      centralPushoutFromOld S' hS' j' (f e) := by
  change centralPushoutInl S' hS' j' (γ 1) * centralPushoutFromOld S' hS' j' (f e) = _
  rw [map_one, map_one, one_mul]

/-- If `f` covers a homomorphism `β` of the quotients, so does the map of central pushouts. -/
theorem centralPushoutMap_rightHom (β : B →* B') (hβ : ∀ e, S'.rightHom (f e) = β (S.rightHom e))
    (x : CentralPushout S hS j) :
    (centralPushoutExtension S' hS' j').rightHom
        (centralPushoutMap S hS j S' hS' j' f α γ hf hγ x) =
      β ((centralPushoutExtension S hS j).rightHom x) := by
  obtain ⟨⟨d, e⟩, rfl⟩ := QuotientGroup.mk'_surjective (centralPushoutRelation S hS j) x
  change centralPushoutProjection S' hS' j'
      (centralPushoutInl S' hS' j' (γ d) * centralPushoutFromOld S' hS' j' (f e)) =
    β (S.rightHom e)
  have h1 : centralPushoutProjection S' hS' j' (centralPushoutInl S' hS' j' (γ d)) = 1 :=
    DFunLike.congr_fun (centralPushoutProjection_comp_inl S' hS' j') (γ d)
  rw [map_mul, h1, one_mul]
  exact hβ e

end CentralPushoutMap

section BaerSumMap

variable {A E₁ E₂ B A' E₁' E₂' B' : Type*} [Group A] [Group E₁] [Group E₂] [Group B]
  [Group A'] [Group E₁'] [Group E₂'] [Group B']
variable (S₁ : GroupExtension A E₁ B) (S₂ : GroupExtension A E₂ B)
  (h₁ : S₁.inl.range ≤ Subgroup.center E₁) (h₂ : S₂.inl.range ≤ Subgroup.center E₂)

/-- The Baer sum of two extensions with commutative middle groups is commutative. -/
theorem baerSum_commute (hc₁ : ∀ x y : E₁, x * y = y * x) (hc₂ : ∀ x y : E₂, x * y = y * x)
    (z z' : BaerSum S₁ S₂ h₁ h₂) : Commute z z' := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (baerSumRelation S₁ S₂ h₁ h₂) z
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (baerSumRelation S₁ S₂ h₁ h₂) z'
  have hxy : x * y = y * x := Subtype.ext (Prod.ext (hc₁ x.val.1 y.val.1) (hc₂ x.val.2 y.val.2))
  change QuotientGroup.mk' (baerSumRelation S₁ S₂ h₁ h₂) x *
      QuotientGroup.mk' (baerSumRelation S₁ S₂ h₁ h₂) y =
    QuotientGroup.mk' (baerSumRelation S₁ S₂ h₁ h₂) y *
      QuotientGroup.mk' (baerSumRelation S₁ S₂ h₁ h₂) x
  rw [← map_mul, ← map_mul, hxy]

variable (S₁' : GroupExtension A' E₁' B') (S₂' : GroupExtension A' E₂' B')
  (h₁' : S₁'.inl.range ≤ Subgroup.center E₁') (h₂' : S₂'.inl.range ≤ Subgroup.center E₂')
  (f₁ : E₁ →* E₁') (f₂ : E₂ →* E₂') (α : A →* A') (β : B →* B')
  (hinl₁ : ∀ a, f₁ (S₁.inl a) = S₁'.inl (α a)) (hinl₂ : ∀ a, f₂ (S₂.inl a) = S₂'.inl (α a))
  (hright₁ : ∀ e, S₁'.rightHom (f₁ e) = β (S₁.rightHom e))
  (hright₂ : ∀ e, S₂'.rightHom (f₂ e) = β (S₂.rightHom e))

/-- The map of Baer sums induced by two homomorphisms of central extensions with the same
restriction `α` to the kernels and over the same homomorphism `β` of the quotients: the class of
`(e₁, e₂)` goes to the class of `(f₁ e₁, f₂ e₂)`. -/
def baerSumMap : BaerSum S₁ S₂ h₁ h₂ →* BaerSum S₁' S₂' h₁' h₂' :=
  QuotientGroup.map (baerSumRelation S₁ S₂ h₁ h₂) (baerSumRelation S₁' S₂' h₁' h₂')
    (pullbackMap S₁.rightHom S₂.rightHom S₁'.rightHom S₂'.rightHom f₁ f₂ β hright₁ hright₂) (by
      intro z hz
      obtain ⟨a, ha⟩ := (mem_baerSumRelation S₁ S₂ h₁ h₂ z).mp hz
      have ha₁ : S₁.inl a = z.val.1 := congrArg Prod.fst ha
      have ha₂ : (S₂.inl a)⁻¹ = z.val.2 := congrArg Prod.snd ha
      apply (mem_baerSumRelation S₁' S₂' h₁' h₂' _).mpr
      refine ⟨α a, Prod.ext ?_ ?_⟩
      · change S₁'.inl (α a) = f₁ z.val.1
        rw [← ha₁, hinl₁]
      · change (S₂'.inl (α a))⁻¹ = f₂ z.val.2
        rw [← ha₂, map_inv, hinl₂])

@[simp] theorem baerSumMap_quotient (z : Pullback S₁.rightHom S₂.rightHom) :
    baerSumMap S₁ S₂ h₁ h₂ S₁' S₂' h₁' h₂' f₁ f₂ α β hinl₁ hinl₂ hright₁ hright₂
        (baerSumQuotient S₁ S₂ h₁ h₂ z) =
      baerSumQuotient S₁' S₂' h₁' h₂'
        (pullbackMap S₁.rightHom S₂.rightHom S₁'.rightHom S₂'.rightHom f₁ f₂ β hright₁ hright₂
          z) :=
  rfl

/-- The map of Baer sums restricts to `α` on the kernels. -/
theorem baerSumMap_inl (a : A) :
    baerSumMap S₁ S₂ h₁ h₂ S₁' S₂' h₁' h₂' f₁ f₂ α β hinl₁ hinl₂ hright₁ hright₂
        ((baerSumExtension S₁ S₂ h₁ h₂).inl a) =
      (baerSumExtension S₁' S₂' h₁' h₂').inl (α a) :=
  congrArg (baerSumQuotient S₁' S₂' h₁' h₂') (Subtype.ext (Prod.ext (hinl₁ a) (map_one f₂)))

/-- The map of Baer sums covers `β`. -/
theorem baerSumMap_rightHom (x : BaerSum S₁ S₂ h₁ h₂) :
    (baerSumExtension S₁' S₂' h₁' h₂').rightHom
        (baerSumMap S₁ S₂ h₁ h₂ S₁' S₂' h₁' h₂' f₁ f₂ α β hinl₁ hinl₂ hright₁ hright₂ x) =
      β ((baerSumExtension S₁ S₂ h₁ h₂).rightHom x) := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (baerSumRelation S₁ S₂ h₁ h₂) x
  exact hright₁ z.val.1

end BaerSumMap

end Langlands.GroupTheory
