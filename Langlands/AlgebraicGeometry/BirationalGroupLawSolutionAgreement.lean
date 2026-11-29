import Langlands.AlgebraicGeometry.BirationalGroupLawSolutionBaseChange
import Langlands.GroupScheme.Descent.Data

/-! # Isomorphisms of solutions which agree with the embeddings -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

namespace BirationalGroupLaw

variable {S X : Scheme.{u}} {f : X ⟶ S}

/-- A solution of a law `m₁` is a solution of every law `m₂` on the same scheme whose domain
lies in that of `m₁` and whose multiplication is the restriction of that of `m₁`. The group,
domain and embedding are unchanged. -/
def Solution.transfer {m₁ m₂ : BirationalGroupLaw f} (σ : m₁.Solution)
    (hD : m₂.domain ≤ m₁.domain) (hmul : m₂.mul = (pullback f f).homOfLE hD ≫ m₁.mul) :
    m₂.Solution where
  group := σ.group
  smooth := σ.smooth
  isSeparated := σ.isSeparated
  locallyOfFiniteType := σ.locallyOfFiniteType
  quasiCompact := σ.quasiCompact
  domain := σ.domain
  domain_dense := σ.domain_dense
  embedding := σ.embedding
  embedding_comp := σ.embedding_comp
  isOpenImmersion_embedding := σ.isOpenImmersion_embedding
  embedding_dense := σ.embedding_dense
  mul_eq T a x y z hx hy hz :=
    σ.mul_eq T (a ≫ (pullback f f).homOfLE hD) x y z
      (by rw [Category.assoc, Scheme.homOfLE_ι_assoc]; exact hx)
      (by rw [Category.assoc, Scheme.homOfLE_ι_assoc]; exact hy)
      (by rw [Category.assoc, ← hmul]; exact hz)

/-- An isomorphism between the groups of two solutions, of possibly different laws on the same
scheme, agrees with the embeddings: it carries the image of a point of the first domain to the
image of the same point of the second domain. -/
def Solution.Agrees {m₁ m₂ : BirationalGroupLaw f} (σ : m₁.Solution) (τ : m₂.Solution)
    (e : σ.group ≅ τ.group) : Prop :=
  ∀ (T : Scheme.{u}) (x : T ⟶ σ.domain.toScheme) (y : T ⟶ τ.domain.toScheme),
    x ≫ σ.domain.ι = y ≫ τ.domain.ι → x ≫ σ.embedding ≫ e.hom.hom.hom.left = y ≫ τ.embedding

namespace Solution

variable {m₁ m₂ m₃ : BirationalGroupLaw f}

/-- The inverse of an agreeing isomorphism agrees. -/
theorem Agrees.symm {σ : m₁.Solution} {τ : m₂.Solution} {e : σ.group ≅ τ.group}
    (he : σ.Agrees τ e) : τ.Agrees σ e.symm := by
  intro T y x hyx
  have h1 := he T x y hyx.symm
  have h2 : e.hom.hom.hom.left ≫ e.inv.hom.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, ← Grp.comp_hom_hom, e.hom_inv_id]
    rfl
  change y ≫ τ.embedding ≫ e.inv.hom.hom.left = x ≫ σ.embedding
  rw [← Category.assoc, ← h1]
  simp only [Category.assoc, h2, Category.comp_id]

/-- The composite of agreeing isomorphisms agrees when the first domain lies in the second. -/
theorem Agrees.trans {σ : m₁.Solution} {τ : m₂.Solution} {υ : m₃.Solution}
    {e : σ.group ≅ τ.group} {e' : τ.group ≅ υ.group} (he : σ.Agrees τ e) (he' : τ.Agrees υ e')
    (hle : σ.domain ≤ τ.domain) : σ.Agrees υ (e ≪≫ e') := by
  intro T x z hxz
  have h1 := he T x (x ≫ X.homOfLE hle) (by rw [Category.assoc, Scheme.homOfLE_ι])
  have h2 := he' T (x ≫ X.homOfLE hle) z (by rw [Category.assoc, Scheme.homOfLE_ι, hxz])
  change x ≫ σ.embedding ≫ (e.hom ≫ e'.hom).hom.hom.left = z ≫ υ.embedding
  rw [Grp.comp_hom_hom, Over.comp_left, ← Category.assoc, ← Category.assoc,
    Category.assoc x, h1, Category.assoc, h2]

end Solution

end BirationalGroupLaw

section BaseChange

/-- The base change of a homomorphism lies over the homomorphism. -/
@[reassoc (attr := simp)]
theorem baseChange_map_left_fst {S S' : Scheme.{u}} (g : S' ⟶ S) {G H : GroupScheme S}
    (φ : G ⟶ H) :
    ((GroupScheme.baseChange g).map φ).hom.hom.left ≫ pullback.fst H.X.hom g =
      pullback.fst G.X.hom g ≫ φ.hom.hom.left :=
  pullback.lift_fst _ _ _

/-- The base change of a homomorphism respects the structure morphisms to `S'`. -/
@[reassoc (attr := simp)]
theorem baseChange_map_left_snd {S S' : Scheme.{u}} (g : S' ⟶ S) {G H : GroupScheme S}
    (φ : G ⟶ H) :
    ((GroupScheme.baseChange g).map φ).hom.hom.left ≫ pullback.snd H.X.hom g =
      pullback.snd G.X.hom g :=
  pullback.lift_snd _ _ _

variable {S S' X X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X}
  {m₁ m₂ : BirationalGroupLaw f}

namespace BirationalGroupLaw.Solution

/-- `Agrees.baseChange` with the domains written explicitly. -/
theorem Agrees.baseChange_aux {σ : m₁.Solution} {τ : m₂.Solution} {e : σ.group ≅ τ.group}
    (he : σ.Agrees τ e) (h : IsPullback a f' f g) (T : Scheme.{u})
    (x : T ⟶ (a ⁻¹ᵁ σ.domain).toScheme) (y : T ⟶ (a ⁻¹ᵁ τ.domain).toScheme)
    (hxy : x ≫ (a ⁻¹ᵁ σ.domain).ι = y ≫ (a ⁻¹ᵁ τ.domain).ι) :
    x ≫ σ.baseChangeEmbedding h ≫ ((GroupScheme.baseChange g).map e.hom).hom.hom.left =
      y ≫ τ.baseChangeEmbedding h := by
  apply pullback.hom_ext
  · simp only [Category.assoc, baseChange_map_left_fst, baseChangeEmbedding_fst_assoc,
      baseChangeEmbedding_fst]
    rw [← Category.assoc, ← Category.assoc y]
    refine he T _ _ ?_
    simp only [Category.assoc, morphismRestrict_ι]
    rw [reassoc_of% hxy]
  · simp only [Category.assoc, baseChange_map_left_snd, baseChangeEmbedding_snd]
    rw [reassoc_of% hxy]

/-- Base change preserves agreement with the embeddings. -/
theorem Agrees.baseChange {σ : m₁.Solution} {τ : m₂.Solution} {e : σ.group ≅ τ.group}
    (he : σ.Agrees τ e) (h : IsPullback a f' f g) :
    (σ.baseChange h).Agrees (τ.baseChange h) ((GroupScheme.baseChange g).mapIso e) :=
  fun T x y hxy => Agrees.baseChange_aux he h T x y hxy

/-- `agrees_pullbackComparison` with the domains and the iterated embedding written
explicitly. -/
theorem agrees_pullbackComparison_aux {S₁ S₂ X₁ X₂ : Scheme.{u}} {g₁ : S₁ ⟶ S} {g₂ : S₂ ⟶ S₁}
    {g₃ : S₂ ⟶ S} (hg : g₂ ≫ g₁ = g₃) {f₁ : X₁ ⟶ S₁} {f₂ : X₂ ⟶ S₂} {a₁ : X₁ ⟶ X}
    {a₂ : X₂ ⟶ X₁} {a₃ : X₂ ⟶ X} (h₁ : IsPullback a₁ f₁ f g₁)
    (h₃ : IsPullback a₃ f₂ f g₃) (ha : a₂ ≫ a₁ = a₃) (σ : m₁.Solution) (T : Scheme.{u})
    (x : T ⟶ (a₂ ⁻¹ᵁ (a₁ ⁻¹ᵁ σ.domain)).toScheme) (y : T ⟶ (a₃ ⁻¹ᵁ σ.domain).toScheme)
    (hxy : x ≫ (a₂ ⁻¹ᵁ (a₁ ⁻¹ᵁ σ.domain)).ι = y ≫ (a₃ ⁻¹ᵁ σ.domain).ι)
    (k : (a₂ ⁻¹ᵁ (a₁ ⁻¹ᵁ σ.domain)).toScheme ⟶
      ((GroupScheme.baseChange g₂).obj ((GroupScheme.baseChange g₁).obj σ.group)).X.left)
    (hk₁ : k ≫ pullback.fst ((GroupScheme.baseChange g₁).obj σ.group).X.hom g₂ =
      (a₂ ∣_ (a₁ ⁻¹ᵁ σ.domain)) ≫ σ.baseChangeEmbedding h₁)
    (hk₂ : k ≫ pullback.snd ((GroupScheme.baseChange g₁).obj σ.group).X.hom g₂ =
      (a₂ ⁻¹ᵁ (a₁ ⁻¹ᵁ σ.domain)).ι ≫ f₂) :
    x ≫ k ≫ (GroupScheme.Descent.pullbackComparison g₁ g₂ g₃ hg σ.group).hom.hom.hom.left =
      y ≫ σ.baseChangeEmbedding h₃ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, GroupScheme.Descent.pullbackComparison_hom_fst]
    rw [reassoc_of% hk₁, baseChangeEmbedding_fst, baseChangeEmbedding_fst]
    simp only [← Category.assoc]
    congr 1
    rw [← cancel_mono σ.domain.ι]
    simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc]
    rw [ha, reassoc_of% hxy]
  · have hw := Over.w (GroupScheme.Descent.pullbackComparison g₁ g₂ g₃ hg σ.group).hom.hom.hom
    simp only [Category.assoc]
    refine (congrArg (x ≫ k ≫ ·) hw).trans ?_
    change x ≫ k ≫ pullback.snd ((GroupScheme.baseChange g₁).obj σ.group).X.hom g₂ = _
    rw [hk₂, baseChangeEmbedding_snd, reassoc_of% hxy]

/-- The comparison between an iterated base change and a direct base change agrees with the
embeddings of the corresponding base changes of a solution. -/
theorem agrees_pullbackComparison {S₁ S₂ X₁ X₂ : Scheme.{u}} {g₁ : S₁ ⟶ S} {g₂ : S₂ ⟶ S₁}
    {g₃ : S₂ ⟶ S} (hg : g₂ ≫ g₁ = g₃) {f₁ : X₁ ⟶ S₁} {f₂ : X₂ ⟶ S₂} {a₁ : X₁ ⟶ X}
    {a₂ : X₂ ⟶ X₁} {a₃ : X₂ ⟶ X} (h₁ : IsPullback a₁ f₁ f g₁) (h₂ : IsPullback a₂ f₂ f₁ g₂)
    (h₃ : IsPullback a₃ f₂ f g₃) (ha : a₂ ≫ a₁ = a₃) (σ : m₁.Solution) :
    ((σ.baseChange h₁).baseChange h₂).Agrees (σ.baseChange h₃)
      (GroupScheme.Descent.pullbackComparison g₁ g₂ g₃ hg σ.group) :=
  fun T x y hxy => agrees_pullbackComparison_aux hg h₁ h₃ ha σ T x y hxy
    ((σ.baseChange h₁).baseChangeEmbedding h₂)
    (baseChangeEmbedding_fst (σ.baseChange h₁) h₂) (baseChangeEmbedding_snd (σ.baseChange h₁) h₂)

end BirationalGroupLaw.Solution

namespace BirationalGroupLaw

variable {S'' X'' : Scheme.{u}} {g₁ g₂ : S'' ⟶ S'} {f'' : X'' ⟶ S''} {a₁ a₂ : X'' ⟶ X'}

/-- Two cartesian squares over the same scheme whose maps to `X` agree give the same comparison of
products. -/
theorem prodMap_comp_eq (h : IsPullback a f' f g) (h₁ : IsPullback a₁ f'' f' g₁)
    (h₂ : IsPullback a₂ f'' f' g₂) (ha : a₁ ≫ a = a₂ ≫ a) :
    prodMap h₁ ≫ prodMap h = prodMap h₂ ≫ prodMap h := by
  apply pullback.hom_ext
  · simp only [Category.assoc, prodMap_fst, prodMap_fst_assoc, ha]
  · simp only [Category.assoc, prodMap_snd, prodMap_snd_assoc, ha]

/-- Two iterated base changes along squares whose maps to `X` agree have the same domain. -/
theorem baseChangeDomain_baseChange_eq (m : BirationalGroupLaw f) (h : IsPullback a f' f g)
    (h₁ : IsPullback a₁ f'' f' g₁) (h₂ : IsPullback a₂ f'' f' g₂) (ha : a₁ ≫ a = a₂ ≫ a) :
    (m.baseChange h).baseChangeDomain h₂ = (m.baseChange h).baseChangeDomain h₁ := by
  change (prodMap h₂ ≫ prodMap h) ⁻¹ᵁ m.domain = (prodMap h₁ ≫ prodMap h) ⁻¹ᵁ m.domain
  rw [prodMap_comp_eq h h₁ h₂ ha]

/-- Two iterated base changes along squares whose maps to `X` agree have the same
multiplication. -/
theorem baseChangeMul_baseChange_eq (m : BirationalGroupLaw f) (h : IsPullback a f' f g)
    (h₁ : IsPullback a₁ f'' f' g₁) (h₂ : IsPullback a₂ f'' f' g₂) (ha : a₁ ≫ a = a₂ ≫ a) :
    (m.baseChange h).baseChangeMul h₂ =
      (pullback f'' f'').homOfLE (baseChangeDomain_baseChange_eq m h h₁ h₂ ha).le ≫
        (m.baseChange h).baseChangeMul h₁ := by
  apply (h₁.paste_horiz h).hom_ext
  · have e₂ := baseChangeMul_a (m.baseChange h) h₂
    have e₁ := baseChangeMul_a (m.baseChange h) h₁
    have e₀ := baseChangeMul_a m h
    calc (m.baseChange h).baseChangeMul h₂ ≫ a₁ ≫ a
        = (m.baseChange h).baseChangeMul h₂ ≫ a₂ ≫ a := by rw [ha]
      _ = (prodMap h₂ ∣_ (prodMap h ⁻¹ᵁ m.domain)) ≫ (prodMap h ∣_ m.domain) ≫ m.mul := by
          rw [reassoc_of% e₂]
          exact congrArg _ e₀
      _ = (pullback f'' f'').homOfLE (baseChangeDomain_baseChange_eq m h h₁ h₂ ha).le ≫
            (prodMap h₁ ∣_ (prodMap h ⁻¹ᵁ m.domain)) ≫ (prodMap h ∣_ m.domain) ≫ m.mul := by
          simp only [← Category.assoc]
          congr 1
          rw [← cancel_mono m.domain.ι]
          simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc]
          rw [← prodMap_comp_eq h h₁ h₂ ha]
          exact (Scheme.homOfLE_ι_assoc _ _ _).symm
      _ = ((pullback f'' f'').homOfLE (baseChangeDomain_baseChange_eq m h h₁ h₂ ha).le ≫
            (m.baseChange h).baseChangeMul h₁) ≫ a₁ ≫ a := by
          rw [Category.assoc, reassoc_of% e₁]
          exact congrArg (fun k => _ ≫ _ ≫ k) e₀.symm
  · rw [Category.assoc, baseChangeMul_comp, baseChangeMul_comp, Scheme.homOfLE_ι_assoc]

end BirationalGroupLaw

end BaseChange

end Langlands.AlgebraicGeometry
