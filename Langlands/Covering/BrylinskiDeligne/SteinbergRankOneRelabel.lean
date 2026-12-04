import Langlands.Covering.BrylinskiDeligne.MatsumotoKernel

/-!
# Relabeling the root indices of a rank-one Steinberg presentation

In the rank-one branch the relations (A), (B′) and (C) of the Steinberg presentation involve
only the root generators, the field operations and the opposite map of the presentation data
(Steinberg, *Lectures on Chevalley Groups*, Chapter 6, printed p. 43). A map of root indices
that commutes with the opposite maps therefore carries Weyl words, torus words and torus
defects to Weyl words, torus words and torus defects, and induces homomorphisms of the
Steinberg groups and of the torus-defect quotients. An equivalence of root indices gives
multiplicative equivalences. The Matsumoto kernel comparison is transported along such
equivalences.
-/

namespace Langlands.Covering.BrylinskiDeligne

universe u₁ u₂ v w

variable {ι₁ : Type u₁} {ι₂ : Type u₂} {F : Type v} [Field F] {G : Type w} [Group G]

namespace SteinbergPresentationData

variable (D₁ : SteinbergPresentationData ι₁) (D₂ : SteinbergPresentationData ι₂)
  {e : ι₁ → ι₂} (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i))
include he

/-- Weyl words are compatible with a map of root indices that commutes with the opposite
maps. -/
theorem weylWord_comp (x : ι₂ → F → G) (i : ι₁) (a : Fˣ) :
    D₁.weylWord (fun j t ↦ x (e j) t) i a = D₂.weylWord x (e i) a := by
  simp only [weylWord, he]

/-- Torus words are compatible with a map of root indices that commutes with the opposite
maps. -/
theorem torusWord_comp (x : ι₂ → F → G) (i : ι₁) (a : Fˣ) :
    D₁.torusWord (fun j t ↦ x (e j) t) i a = D₂.torusWord x (e i) a := by
  simp only [torusWord, weylWord_comp D₁ D₂ he]

/-- Torus defects are compatible with a map of root indices that commutes with the opposite
maps. -/
theorem torusDefectWord_comp (x : ι₂ → F → G) (i : ι₁) (a b : Fˣ) :
    D₁.torusDefectWord (fun j t ↦ x (e j) t) i a b = D₂.torusDefectWord x (e i) a b := by
  simp only [torusDefectWord, torusWord_comp D₁ D₂ he]

/-- In the rank-one branch, elements satisfying the Steinberg equations of `D₂` satisfy those
of `D₁` after composing with a map of root indices that commutes with the opposite maps. -/
theorem satisfiesSteinbergRelations_comp (h₁ : D₁.rank = .one) (h₂ : D₂.rank = .one)
    {x : ι₂ → F → G} (hx : D₂.SatisfiesSteinbergRelations x) :
    D₁.SatisfiesSteinbergRelations (fun j t ↦ x (e j) t) := by
  obtain ⟨hadd, hrel⟩ := hx
  refine ⟨fun i s t ↦ hadd (e i) s t, ?_⟩
  rw [h₂] at hrel
  rw [h₁]
  intro i a u
  rw [weylWord_comp D₁ D₂ he, weylWord_comp D₁ D₂ he]
  beta_reduce
  rw [he]
  exact hrel (e i) a u

/-- Torus multiplicativity is preserved by composing with a map of root indices that commutes
with the opposite maps. -/
theorem satisfiesTorusRelations_comp {x : ι₂ → F → G} (hx : D₂.SatisfiesTorusRelations x) :
    D₁.SatisfiesTorusRelations (fun j t ↦ x (e j) t) := by
  intro i a b
  rw [torusWord_comp D₁ D₂ he, torusWord_comp D₁ D₂ he, torusWord_comp D₁ D₂ he]
  exact hx (e i) a b

end SteinbergPresentationData

variable {D₁ : SteinbergPresentationData ι₁} {D₂ : SteinbergPresentationData ι₂}
  (h₁ : D₁.rank = .one) (h₂ : D₂.rank = .one)

namespace SteinbergGroup

/-- The homomorphism of rank-one Steinberg groups induced by a map of root indices that
commutes with the opposite maps: `x_i(t) ↦ x_{e i}(t)`. -/
def relabel (e : ι₁ → ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i)) :
    SteinbergGroup F D₁ →* SteinbergGroup F D₂ :=
  evaluate D₁ (fun j t ↦ rootGenerator D₂ (e j) t)
    (D₁.satisfiesSteinbergRelations_comp D₂ he h₁ h₂
      (rootGenerator_satisfiesSteinbergRelations D₂))

@[simp]
theorem relabel_rootGenerator (e : ι₁ → ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i))
    (i : ι₁) (t : F) :
    relabel h₁ h₂ e he (rootGenerator D₁ i t) = rootGenerator D₂ (e i) t :=
  evaluate_rootGenerator _ _ _ i t

theorem relabel_torusDefect (e : ι₁ → ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i))
    (i : ι₁) (a b : Fˣ) :
    relabel (F := F) h₁ h₂ e he (torusDefect D₁ i a b) = torusDefect D₂ (e i) a b := by
  rw [torusDefect, SteinbergPresentationData.map_torusDefectWord]
  simp only [relabel_rootGenerator]
  exact SteinbergPresentationData.torusDefectWord_comp D₁ D₂ he _ i a b

theorem relabel_comp_relabel {ι₃ : Type*} {D₃ : SteinbergPresentationData ι₃}
    (h₃ : D₃.rank = .one) (e : ι₁ → ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i))
    (e' : ι₂ → ι₃) (he' : ∀ i, e' (D₂.opposite i) = D₃.opposite (e' i)) :
    (relabel (F := F) h₂ h₃ e' he').comp (relabel h₁ h₂ e he) =
      relabel h₁ h₃ (e' ∘ e) (fun i ↦ by simp only [Function.comp_apply, he, he']) := by
  apply hom_ext
  intro i t
  simp only [MonoidHom.comp_apply, relabel_rootGenerator, Function.comp_apply]

/-- An equivalence of root indices commuting with the opposite maps induces a multiplicative
equivalence of the rank-one Steinberg groups. -/
def relabelEquiv (e : ι₁ ≃ ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i)) :
    SteinbergGroup F D₁ ≃* SteinbergGroup F D₂ :=
  have he' : ∀ j, e.symm (D₂.opposite j) = D₁.opposite (e.symm j) := fun j ↦ by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  MonoidHom.toMulEquiv (relabel h₁ h₂ e he) (relabel h₂ h₁ e.symm he')
    (by
      rw [relabel_comp_relabel]
      apply hom_ext
      intro i t
      simp only [relabel_rootGenerator, Function.comp_apply, Equiv.symm_apply_apply,
        MonoidHom.id_apply])
    (by
      rw [relabel_comp_relabel]
      apply hom_ext
      intro i t
      simp only [relabel_rootGenerator, Function.comp_apply, Equiv.apply_symm_apply,
        MonoidHom.id_apply])

@[simp]
theorem relabelEquiv_apply (e : ι₁ ≃ ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i))
    (g : SteinbergGroup F D₁) :
    relabelEquiv h₁ h₂ e he g = relabel h₁ h₂ e he g :=
  rfl

end SteinbergGroup

namespace TorusDefectQuotient

/-- The homomorphism of rank-one torus-defect quotients induced by a map of root indices that
commutes with the opposite maps: `x_i(t) ↦ x_{e i}(t)`. -/
def relabel (e : ι₁ → ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i)) :
    TorusDefectQuotient F D₁ →* TorusDefectQuotient F D₂ :=
  evaluate D₁ (fun j t ↦ rootGenerator D₂ (e j) t)
    (D₁.satisfiesSteinbergRelations_comp D₂ he h₁ h₂
      (rootGenerator_satisfiesSteinbergRelations D₂))
    (D₁.satisfiesTorusRelations_comp D₂ he (rootGenerator_satisfiesTorusRelations D₂))

@[simp]
theorem relabel_rootGenerator (e : ι₁ → ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i))
    (i : ι₁) (t : F) :
    relabel h₁ h₂ e he (rootGenerator D₁ i t) = rootGenerator D₂ (e i) t :=
  evaluate_rootGenerator _ _ _ _ i t

theorem relabel_comp_relabel {ι₃ : Type*} {D₃ : SteinbergPresentationData ι₃}
    (h₃ : D₃.rank = .one) (e : ι₁ → ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i))
    (e' : ι₂ → ι₃) (he' : ∀ i, e' (D₂.opposite i) = D₃.opposite (e' i)) :
    (relabel (F := F) h₂ h₃ e' he').comp (relabel h₁ h₂ e he) =
      relabel h₁ h₃ (e' ∘ e) (fun i ↦ by simp only [Function.comp_apply, he, he']) := by
  apply hom_ext
  intro i t
  simp only [MonoidHom.comp_apply, relabel_rootGenerator, Function.comp_apply]

/-- An equivalence of root indices commuting with the opposite maps induces a multiplicative
equivalence of the rank-one torus-defect quotients. -/
def relabelEquiv (e : ι₁ ≃ ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i)) :
    TorusDefectQuotient F D₁ ≃* TorusDefectQuotient F D₂ :=
  have he' : ∀ j, e.symm (D₂.opposite j) = D₁.opposite (e.symm j) := fun j ↦ by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  MonoidHom.toMulEquiv (relabel h₁ h₂ e he) (relabel h₂ h₁ e.symm he')
    (by
      rw [relabel_comp_relabel]
      apply hom_ext
      intro i t
      simp only [relabel_rootGenerator, Function.comp_apply, Equiv.symm_apply_apply,
        MonoidHom.id_apply])
    (by
      rw [relabel_comp_relabel]
      apply hom_ext
      intro i t
      simp only [relabel_rootGenerator, Function.comp_apply, Equiv.apply_symm_apply,
        MonoidHom.id_apply])

@[simp]
theorem relabelEquiv_apply (e : ι₁ ≃ ι₂) (he : ∀ i, e (D₁.opposite i) = D₂.opposite (e i))
    (g : TorusDefectQuotient F D₁) :
    relabelEquiv h₁ h₂ e he g = relabel h₁ h₂ e he g :=
  rfl

end TorusDefectQuotient

namespace SteinbergGroup

variable {A : Type*} [CommGroup A]

/-- The Matsumoto kernel comparison is transported along a multiplicative equivalence of
Steinberg groups that carries the torus defect at each specified root of the source to the
torus defect at a specified root of the target. -/
theorem HasMatsumotoKernel.comp_mulEquiv {q : SteinbergGroup F D₂ →* G} {roots₂ : Set ι₂}
    {symbol : Fˣ → Fˣ → A} (hq : HasMatsumotoKernel q roots₂ symbol)
    (f : SteinbergGroup F D₁ ≃* SteinbergGroup F D₂) {roots₁ : Set ι₁} (σ : ι₁ → ι₂)
    (hσ : ∀ i ∈ roots₁, σ i ∈ roots₂)
    (hf : ∀ i ∈ roots₁, ∀ a b : Fˣ, f (torusDefect D₁ i a b) = torusDefect D₂ (σ i) a b) :
    HasMatsumotoKernel (q.comp f.toMonoidHom) roots₁ symbol := by
  obtain ⟨hcenter, e₂, he₂⟩ := hq
  have hker (x : SteinbergGroup F D₁) : x ∈ (q.comp f.toMonoidHom).ker ↔ f x ∈ q.ker := by
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  refine ⟨?_, ?_⟩
  · intro x hx
    have hfx := hcenter ((hker x).1 hx)
    rw [Subgroup.mem_center_iff] at hfx ⊢
    intro y
    apply f.injective
    rw [map_mul, map_mul]
    exact hfx (f y)
  · let g : q.ker ≃* (q.comp f.toMonoidHom).ker :=
      { toFun := fun z ↦ ⟨f.symm z, (hker _).2 (by rw [f.apply_symm_apply]; exact z.2)⟩
        invFun := fun z ↦ ⟨f z, (hker _).1 z.2⟩
        left_inv := fun z ↦ Subtype.ext (f.apply_symm_apply (z : SteinbergGroup F D₂))
        right_inv := fun z ↦ Subtype.ext (f.symm_apply_apply (z : SteinbergGroup F D₁))
        map_mul' := fun z z' ↦ Subtype.ext (map_mul f.symm (z : SteinbergGroup F D₂) z') }
    refine ⟨e₂.trans g, fun i hi a b ↦ ?_⟩
    change f.symm (e₂ (symbol a b) : SteinbergGroup F D₂) = _
    rw [he₂ (σ i) (hσ i hi) a b, ← hf i hi a b, f.symm_apply_apply]

end SteinbergGroup

end Langlands.Covering.BrylinskiDeligne
