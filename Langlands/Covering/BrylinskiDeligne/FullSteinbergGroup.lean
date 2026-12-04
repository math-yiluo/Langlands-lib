import Langlands.Covering.BrylinskiDeligne.SteinbergCharacterAction

/-!
# The Steinberg group with all of the relations (A), (B) and (B′)

`SteinbergGroup F D` imposes root additivity (A) together with either the commutator formula
(B) or the rank-one Weyl conjugation formula (B′), according to the rank branch `D.rank`. This
module imposes all three families at once, independently of `D.rank`:

* `SteinbergPresentationData.withRank D r`: the same data with the rank branch `r`.
* `SteinbergPresentationData.fullSteinbergRelations D`: the relators of both rank branches.
* `FullSteinbergGroup F D` and `FullTorusDefectQuotient F D`: the presented groups, without and
  with the torus multiplicativity relators (C).
* `FullSteinbergGroup.evaluate`, `hom_ext` and their counterparts for `FullTorusDefectQuotient`:
  the universal properties on the root generators.
* `FullSteinbergGroup.ofSteinberg D r`: the quotient map from the Steinberg group of either rank
  branch.
* `FullSteinbergGroup.toTorusDefectQuotient` and `ker_toTorusDefectQuotient`: the map to the
  torus-defect quotient and its kernel, the normal closure of the torus defects.
* `SteinbergPresentationData.fullRootCharacters D F`, `FullSteinbergGroup.characterAction` and
  `FullTorusDefectQuotient.characterAction`: scaling of the root generators by compatible
  functions, as for the Steinberg group of the rank branch at least two.
-/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupTheory
open scoped commutatorElement

universe u v w

variable {ι : Type u} {F : Type v} [Field F] {G : Type w} [Group G]

namespace SteinbergPresentationData

variable (D : SteinbergPresentationData ι)

/-- The same presentation data with the rank branch `r`. -/
def withRank (r : SteinbergRank) : SteinbergPresentationData ι :=
  { D with rank := r }

@[simp] theorem withRank_rank (r : SteinbergRank) : (D.withRank r).rank = r :=
  rfl

@[simp] theorem withRank_opposite (r : SteinbergRank) : (D.withRank r).opposite = D.opposite :=
  rfl

@[simp] theorem withRank_commutatorTerms (r : SteinbergRank) (α β : ι)
    (h : β ≠ D.opposite α) : (D.withRank r).commutatorTerms α β h = D.commutatorTerms α β h :=
  rfl

/-- The relators of both rank branches: root additivity (A), the commutator formula (B) and the
rank-one Weyl conjugation formula (B′). -/
def fullSteinbergRelations : Set (FreeGroup (ι × F)) :=
  (D.withRank .one).steinbergRelations ∪ (D.withRank .atLeastTwo).steinbergRelations

/-- The full relators together with the torus multiplicativity relators (C). -/
def fullTorusQuotientRelations : Set (FreeGroup (ι × F)) :=
  D.fullSteinbergRelations ∪ D.torusRelations

/-- The equations (A), (B) and (B′) in the target group. -/
def SatisfiesFullSteinbergRelations (x : ι → F → G) : Prop :=
  (D.withRank .one).SatisfiesSteinbergRelations x ∧
    (D.withRank .atLeastTwo).SatisfiesSteinbergRelations x

/-- The full Steinberg equations hold exactly when free evaluation kills the full relators. -/
theorem lift_eq_one_iff_full (x : ι → F → G) :
    (∀ r ∈ D.fullSteinbergRelations, FreeGroup.lift (fun p : ι × F ↦ x p.1 p.2) r = 1) ↔
      D.SatisfiesFullSteinbergRelations x := by
  rw [fullSteinbergRelations, Set.forall_mem_union, lift_eq_one_iff_steinberg,
    lift_eq_one_iff_steinberg]
  rfl

/-- The equations of either rank branch follow from the full equations. -/
theorem SatisfiesFullSteinbergRelations.withRank {x : ι → F → G}
    (hx : D.SatisfiesFullSteinbergRelations x) (r : SteinbergRank) :
    (D.withRank r).SatisfiesSteinbergRelations x := by
  cases r
  · exact hx.1
  · exact hx.2

/-- A homomorphism carries a family satisfying the Steinberg equations of a rank branch to such
a family. -/
theorem satisfiesSteinbergRelations_map {H : Type*} [Group H] {x : ι → F → G}
    (hx : D.SatisfiesSteinbergRelations x) (f : G →* H) :
    D.SatisfiesSteinbergRelations (fun α t ↦ f (x α t)) := by
  obtain ⟨hA, hB⟩ := hx
  refine ⟨fun α s t ↦ by rw [← map_mul, hA], ?_⟩
  revert hB
  cases D.rank with
  | one =>
    intro hB α a u
    simp only [← map_weylWord, ← map_mul, hB]
  | atLeastTwo =>
    intro hB α β h t u
    rw [← map_commutatorElement, hB α β h, map_commutatorProduct]

/-- A homomorphism carries a family satisfying the full Steinberg equations to such a family. -/
theorem satisfiesFullSteinbergRelations_map {H : Type*} [Group H] {x : ι → F → G}
    (hx : D.SatisfiesFullSteinbergRelations x) (f : G →* H) :
    D.SatisfiesFullSteinbergRelations (fun α t ↦ f (x α t)) :=
  ⟨satisfiesSteinbergRelations_map _ hx.1 f, satisfiesSteinbergRelations_map _ hx.2 f⟩

/-- A homomorphism carries a family satisfying torus multiplicativity to such a family. -/
theorem satisfiesTorusRelations_map {H : Type*} [Group H] {x : ι → F → G}
    (hx : D.SatisfiesTorusRelations x) (f : G →* H) :
    D.SatisfiesTorusRelations (fun α t ↦ f (x α t)) := by
  intro α a b
  rw [← map_torusWord, ← map_torusWord, ← map_torusWord, ← map_mul, hx α a b]

/-- The compatible functions for the full presentation: those of the rank branch at least two,
which are multiplicative along the ordered commutator terms. -/
abbrev fullRootCharacters (F : Type v) [Field F] : Subgroup (ι → Fˣ) :=
  (D.withRank .atLeastTwo).rootCharacters F

/-- A compatible function for the full presentation is compatible for either rank branch. -/
theorem fullRootCharacters_le (r : SteinbergRank) :
    D.fullRootCharacters F ≤ (D.withRank r).rootCharacters F := by
  intro χ hχ
  refine ⟨hχ.1, fun hr α β h term hterm ↦ hχ.2 rfl α β h term hterm⟩

/-- Scaling by a compatible function preserves the full Steinberg equations. -/
theorem satisfiesFullSteinbergRelations_scaleFamily {x : ι → F → G}
    (hx : D.SatisfiesFullSteinbergRelations x) {χ : ι → Fˣ} (hχ : χ ∈ D.fullRootCharacters F) :
    D.SatisfiesFullSteinbergRelations (scaleFamily χ x) :=
  ⟨satisfiesSteinbergRelations_scaleFamily hx.1 (D.fullRootCharacters_le .one hχ),
    satisfiesSteinbergRelations_scaleFamily hx.2 hχ⟩

end SteinbergPresentationData

open SteinbergPresentationData

/-- The Steinberg group with all of the relations (A), (B) and (B′). -/
abbrev FullSteinbergGroup (F : Type v) [Field F] (D : SteinbergPresentationData ι) :=
  PresentedGroup (D.fullSteinbergRelations (F := F))

/-- The full Steinberg presentation with the torus multiplicativity relators (C). -/
abbrev FullTorusDefectQuotient (F : Type v) [Field F] (D : SteinbergPresentationData ι) :=
  PresentedGroup (D.fullTorusQuotientRelations (F := F))

variable (D : SteinbergPresentationData ι)

private theorem lift_presentedGenerators' {A : Type*} (rels : Set (FreeGroup A)) :
    FreeGroup.lift (PresentedGroup.of (rels := rels)) = PresentedGroup.mk rels :=
  FreeGroup.ext_hom _ _ (fun _ ↦ FreeGroup.lift_apply_of)

namespace FullSteinbergGroup

/-- The distinguished root generator of the full Steinberg group. -/
def rootGenerator (α : ι) (t : F) : FullSteinbergGroup F D :=
  PresentedGroup.of (α, t)

/-- The Weyl word of the full Steinberg group. -/
abbrev weylWord (α : ι) (a : Fˣ) : FullSteinbergGroup F D :=
  D.weylWord (rootGenerator D) α a

/-- The torus word of the full Steinberg group. -/
abbrev torusWord (α : ι) (a : Fˣ) : FullSteinbergGroup F D :=
  D.torusWord (rootGenerator D) α a

/-- The torus defect `h_α(a) h_α(b) h_α(ab)⁻¹` in the full Steinberg group. -/
abbrev torusDefect (α : ι) (a b : Fˣ) : FullSteinbergGroup F D :=
  D.torusDefectWord (rootGenerator D) α a b

/-- The root generators satisfy the full Steinberg equations. -/
theorem rootGenerator_satisfiesFullSteinbergRelations :
    D.SatisfiesFullSteinbergRelations (rootGenerator (F := F) D) := by
  refine (D.lift_eq_one_iff_full _).mp fun r hr ↦ ?_
  change FreeGroup.lift PresentedGroup.of r = 1
  rw [lift_presentedGenerators']
  exact PresentedGroup.one_of_mem hr

/-- Evaluation in a group whose chosen elements satisfy the full Steinberg equations. -/
def evaluate (x : ι → F → G) (hx : D.SatisfiesFullSteinbergRelations x) :
    FullSteinbergGroup F D →* G :=
  PresentedGroup.toGroup ((D.lift_eq_one_iff_full x).mpr hx)

@[simp] theorem evaluate_rootGenerator (x : ι → F → G)
    (hx : D.SatisfiesFullSteinbergRelations x) (α : ι) (t : F) :
    evaluate D x hx (rootGenerator D α t) = x α t :=
  PresentedGroup.toGroup.of _

/-- The images of the root generators determine a homomorphism from the full Steinberg group. -/
theorem hom_ext {f g : FullSteinbergGroup F D →* G}
    (h : ∀ α t, f (rootGenerator D α t) = g (rootGenerator D α t)) : f = g :=
  PresentedGroup.ext (fun ⟨α, t⟩ ↦ h α t)

/-- The quotient map from the Steinberg group of the rank branch `r`. -/
def ofSteinberg (r : SteinbergRank) : SteinbergGroup F (D.withRank r) →* FullSteinbergGroup F D :=
  PresentedGroup.map (MonoidHom.id _) (fun _ hr ↦ by
    cases r
    · exact Or.inl hr
    · exact Or.inr hr)

@[simp] theorem ofSteinberg_rootGenerator (r : SteinbergRank) (α : ι) (t : F) :
    ofSteinberg D r (SteinbergGroup.rootGenerator _ α t) = rootGenerator D α t :=
  rfl

theorem ofSteinberg_surjective (r : SteinbergRank) :
    Function.Surjective (ofSteinberg (F := F) D r) := by
  intro y
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective _ y
  exact ⟨PresentedGroup.mk _ g, rfl⟩

@[simp] theorem ofSteinberg_weylWord (r : SteinbergRank) (α : ι) (a : Fˣ) :
    ofSteinberg D r (SteinbergGroup.weylWord _ α a) = weylWord (F := F) D α a := by
  rw [SteinbergGroup.weylWord, map_weylWord]
  rfl

@[simp] theorem ofSteinberg_torusWord (r : SteinbergRank) (α : ι) (a : Fˣ) :
    ofSteinberg D r (SteinbergGroup.torusWord _ α a) = torusWord (F := F) D α a := by
  rw [SteinbergGroup.torusWord, map_torusWord]
  rfl

@[simp] theorem ofSteinberg_torusDefect (r : SteinbergRank) (α : ι) (a b : Fˣ) :
    ofSteinberg D r (SteinbergGroup.torusDefect _ α a b) = torusDefect (F := F) D α a b := by
  rw [SteinbergGroup.torusDefect, map_torusDefectWord]
  rfl

end FullSteinbergGroup

namespace FullTorusDefectQuotient

/-- The distinguished root generator of the full torus-defect quotient. -/
def rootGenerator (α : ι) (t : F) : FullTorusDefectQuotient F D :=
  PresentedGroup.of (α, t)

/-- The Weyl word of the full torus-defect quotient. -/
abbrev weylWord (α : ι) (a : Fˣ) : FullTorusDefectQuotient F D :=
  D.weylWord (rootGenerator D) α a

/-- The torus word of the full torus-defect quotient. -/
abbrev torusWord (α : ι) (a : Fˣ) : FullTorusDefectQuotient F D :=
  D.torusWord (rootGenerator D) α a

/-- The root generators satisfy the full Steinberg equations. -/
theorem rootGenerator_satisfiesFullSteinbergRelations :
    D.SatisfiesFullSteinbergRelations (rootGenerator (F := F) D) := by
  refine (D.lift_eq_one_iff_full _).mp fun r hr ↦ ?_
  change FreeGroup.lift PresentedGroup.of r = 1
  rw [lift_presentedGenerators']
  exact PresentedGroup.one_of_mem (Or.inl hr)

/-- The root generators satisfy torus multiplicativity. -/
theorem rootGenerator_satisfiesTorusRelations :
    D.SatisfiesTorusRelations (rootGenerator (F := F) D) := by
  refine (D.lift_eq_one_iff_torus _).mp fun r hr ↦ ?_
  change FreeGroup.lift PresentedGroup.of r = 1
  rw [lift_presentedGenerators']
  exact PresentedGroup.one_of_mem (Or.inr hr)

/-- The torus defect `h_α(a) h_α(b) h_α(ab)⁻¹` in the full torus-defect quotient. -/
abbrev torusDefect (α : ι) (a b : Fˣ) : FullTorusDefectQuotient F D :=
  D.torusDefectWord (rootGenerator D) α a b

/-- Every torus defect is trivial in the full torus-defect quotient. -/
theorem torusDefect_eq_one (α : ι) (a b : Fˣ) : torusDefect (F := F) D α a b = 1 :=
  mul_inv_eq_one.2 (rootGenerator_satisfiesTorusRelations D α a b)

/-- Evaluation when the chosen elements satisfy the full Steinberg and torus equations. -/
def evaluate (x : ι → F → G) (hx : D.SatisfiesFullSteinbergRelations x)
    (ht : D.SatisfiesTorusRelations x) : FullTorusDefectQuotient F D →* G :=
  PresentedGroup.toGroup (Set.forall_mem_union.mpr
    ⟨(D.lift_eq_one_iff_full x).mpr hx, (D.lift_eq_one_iff_torus x).mpr ht⟩)

@[simp] theorem evaluate_rootGenerator (x : ι → F → G)
    (hx : D.SatisfiesFullSteinbergRelations x) (ht : D.SatisfiesTorusRelations x) (α : ι)
    (t : F) : evaluate D x hx ht (rootGenerator D α t) = x α t :=
  PresentedGroup.toGroup.of _

/-- The images of the root generators determine a homomorphism from the full torus-defect
quotient. -/
theorem hom_ext {f g : FullTorusDefectQuotient F D →* G}
    (h : ∀ α t, f (rootGenerator D α t) = g (rootGenerator D α t)) : f = g :=
  PresentedGroup.ext (fun ⟨α, t⟩ ↦ h α t)

end FullTorusDefectQuotient

namespace FullSteinbergGroup

/-- Adding the torus relators induces the map that sends each root generator to its
counterpart. -/
def toTorusDefectQuotient : FullSteinbergGroup F D →* FullTorusDefectQuotient F D :=
  PresentedGroup.map (MonoidHom.id _) (fun _ hr ↦ Or.inl hr)

@[simp] theorem toTorusDefectQuotient_rootGenerator (α : ι) (t : F) :
    toTorusDefectQuotient D (rootGenerator D α t) = FullTorusDefectQuotient.rootGenerator D α t :=
  rfl

theorem toTorusDefectQuotient_surjective :
    Function.Surjective (toTorusDefectQuotient (F := F) D) := by
  intro y
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective _ y
  exact ⟨PresentedGroup.mk _ g, rfl⟩

/-- The map to the torus-defect quotient kills exactly the normal closure of the torus
defects. -/
theorem ker_toTorusDefectQuotient :
    (toTorusDefectQuotient (F := F) D).ker =
      Subgroup.normalClosure (⋃ (α : ι) (a : Fˣ) (b : Fˣ), {torusDefect D α a b}) := by
  unfold toTorusDefectQuotient PresentedGroup.map
  erw [QuotientGroup.ker_map]
  rw [Subgroup.comap_id, SteinbergPresentationData.fullTorusQuotientRelations,
    Subgroup.normalClosure_union, Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq,
    Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective _)]
  simp only [SteinbergPresentationData.torusRelations, Set.image_iUnion, Set.image_singleton,
    SteinbergPresentationData.map_torusDefectWord]
  rfl

/-- Every torus defect lies in the kernel of the map to the torus-defect quotient. -/
theorem torusDefect_mem_ker (α : ι) (a b : Fˣ) :
    torusDefect D α a b ∈ (toTorusDefectQuotient (F := F) D).ker := by
  rw [ker_toTorusDefectQuotient]
  exact Subgroup.subset_normalClosure
    (Set.mem_iUnion.2 ⟨α, Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, rfl⟩⟩⟩)

@[simp] theorem toTorusDefectQuotient_torusWord (α : ι) (a : Fˣ) :
    toTorusDefectQuotient D (torusWord D α a) = FullTorusDefectQuotient.torusWord (F := F) D α a := by
  rw [FullSteinbergGroup.torusWord, map_torusWord]
  rfl

/-- Evaluation after the quotient map agrees with evaluation on the full Steinberg group. -/
theorem evaluate_comp_toTorusDefectQuotient (x : ι → F → G)
    (hx : D.SatisfiesFullSteinbergRelations x) (ht : D.SatisfiesTorusRelations x) :
    (FullTorusDefectQuotient.evaluate D x hx ht).comp (toTorusDefectQuotient D) =
      evaluate D x hx := by
  apply hom_ext D
  intro α t
  simp only [MonoidHom.comp_apply, toTorusDefectQuotient_rootGenerator,
    FullTorusDefectQuotient.evaluate_rootGenerator, evaluate_rootGenerator]

/-- The endomorphism of the full Steinberg group with `x_α(t) ↦ x_α(χ(α) t)`. -/
def characterEndomorphism (χ : D.fullRootCharacters F) :
    FullSteinbergGroup F D →* FullSteinbergGroup F D :=
  evaluate D (scaleFamily (χ : ι → Fˣ) (rootGenerator D))
    (satisfiesFullSteinbergRelations_scaleFamily D
      (rootGenerator_satisfiesFullSteinbergRelations D) χ.2)

@[simp] theorem characterEndomorphism_rootGenerator (χ : D.fullRootCharacters F) (α : ι)
    (t : F) :
    characterEndomorphism D χ (rootGenerator D α t) =
      rootGenerator D α (((χ : ι → Fˣ) α : F) * t) :=
  evaluate_rootGenerator _ _ _ α t

theorem characterEndomorphism_one :
    characterEndomorphism D (1 : D.fullRootCharacters F) = MonoidHom.id _ :=
  hom_ext D fun α t => by simp

theorem characterEndomorphism_mul (χ ψ : D.fullRootCharacters F) :
    characterEndomorphism D (χ * ψ) =
      (characterEndomorphism D χ).comp (characterEndomorphism D ψ) :=
  hom_ext D fun α t => by
    simp only [characterEndomorphism_rootGenerator, MonoidHom.comp_apply, Subgroup.coe_mul,
      Pi.mul_apply, Units.val_mul, mul_assoc]

/-- The action of the compatible functions on the full Steinberg group by
`x_α(t) ↦ x_α(χ(α) t)`. -/
def characterAction : D.fullRootCharacters F →* MulAut (FullSteinbergGroup F D) where
  toFun χ := MonoidHom.toMulEquiv (characterEndomorphism D χ) (characterEndomorphism D χ⁻¹)
    (by rw [← characterEndomorphism_mul, inv_mul_cancel, characterEndomorphism_one])
    (by rw [← characterEndomorphism_mul, mul_inv_cancel, characterEndomorphism_one])
  map_one' := MulEquiv.ext fun g => by
    change characterEndomorphism D 1 g = g
    rw [characterEndomorphism_one, MonoidHom.id_apply]
  map_mul' χ ψ := MulEquiv.ext fun g => by
    change characterEndomorphism D (χ * ψ) g =
      characterEndomorphism D χ (characterEndomorphism D ψ g)
    rw [characterEndomorphism_mul, MonoidHom.comp_apply]

@[simp] theorem characterAction_apply (χ : D.fullRootCharacters F) (g : FullSteinbergGroup F D) :
    characterAction D χ g = characterEndomorphism D χ g :=
  rfl

@[simp] theorem characterAction_rootGenerator (χ : D.fullRootCharacters F) (α : ι) (t : F) :
    characterAction D χ (rootGenerator D α t) =
      rootGenerator D α (((χ : ι → Fˣ) α : F) * t) :=
  characterEndomorphism_rootGenerator D χ α t

/-- The action on Weyl words: `w_α(a) ↦ w_α(χ(α) a)`. -/
theorem characterAction_weylWord (χ : D.fullRootCharacters F) (α : ι) (a : Fˣ) :
    characterAction D χ (weylWord D α a) = weylWord D α ((χ : ι → Fˣ) α * a) := by
  rw [characterAction_apply, FullSteinbergGroup.weylWord, SteinbergPresentationData.map_weylWord]
  simp only [characterEndomorphism_rootGenerator]
  exact weylWord_scaleFamily χ.2 (rootGenerator D) α a

/-- The action on torus words: `h_α(a) ↦ h_α(χ(α) a) h_α(χ(α))⁻¹`. -/
theorem characterAction_torusWord (χ : D.fullRootCharacters F) (α : ι) (a : Fˣ) :
    characterAction D χ (torusWord D α a) =
      torusWord D α ((χ : ι → Fˣ) α * a) * (torusWord D α ((χ : ι → Fˣ) α))⁻¹ := by
  rw [characterAction_apply, FullSteinbergGroup.torusWord, SteinbergPresentationData.map_torusWord]
  simp only [characterEndomorphism_rootGenerator]
  exact torusWord_scaleFamily (rootGenerator_satisfiesFullSteinbergRelations D).2 χ.2 α a

/-- An automorphism `σ` of the base of a universal central extension `p` of the full Steinberg
group that satisfies `σ(p(x_α(t))) = p(x_α(χ(α) t))` lifts to the action of `χ`. -/
theorem characterAction_eq_liftAut {p : FullSteinbergGroup F D →* G}
    (hp : IsUniversalCentralExtension.{max u v} p) (σ : MulAut G) (χ : D.fullRootCharacters F)
    (hσ : ∀ α t, σ (p (rootGenerator D α t)) =
      p (rootGenerator D α (((χ : ι → Fˣ) α : F) * t))) :
    characterAction D χ = hp.liftAut σ := by
  refine hp.liftAut_unique σ _ fun g => ?_
  have h : p.comp (characterAction D χ).toMonoidHom = σ.toMonoidHom.comp p :=
    hom_ext D fun α t => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, characterAction_rootGenerator,
        hσ]
  exact DFunLike.congr_fun h g

/-- The quotient map from the Steinberg group of a rank branch intertwines the two scaling
actions. -/
theorem ofSteinberg_characterAction (r : SteinbergRank) (χ : D.fullRootCharacters F)
    (g : SteinbergGroup F (D.withRank r)) :
    ofSteinberg D r (SteinbergGroup.characterAction _ ⟨χ, D.fullRootCharacters_le r χ.2⟩ g) =
      characterAction D χ (ofSteinberg D r g) := by
  have h : (ofSteinberg D r).comp
      (SteinbergGroup.characterEndomorphism _ ⟨χ, D.fullRootCharacters_le r χ.2⟩) =
      (characterEndomorphism D χ).comp (ofSteinberg D r) :=
    SteinbergGroup.hom_ext _ fun α t => by
      simp only [MonoidHom.comp_apply, SteinbergGroup.characterEndomorphism_rootGenerator,
        ofSteinberg_rootGenerator, characterEndomorphism_rootGenerator]
  exact DFunLike.congr_fun h g

end FullSteinbergGroup

namespace FullTorusDefectQuotient

/-- The endomorphism of the full torus-defect quotient with `x_α(t) ↦ x_α(χ(α) t)`. -/
def characterEndomorphism (χ : D.fullRootCharacters F) :
    FullTorusDefectQuotient F D →* FullTorusDefectQuotient F D :=
  evaluate D (scaleFamily (χ : ι → Fˣ) (rootGenerator D))
    (satisfiesFullSteinbergRelations_scaleFamily D
      (rootGenerator_satisfiesFullSteinbergRelations D) χ.2)
    (satisfiesTorusRelations_scaleFamily (rootGenerator_satisfiesFullSteinbergRelations D).2
      (rootGenerator_satisfiesTorusRelations D) χ.2)

@[simp] theorem characterEndomorphism_rootGenerator (χ : D.fullRootCharacters F) (α : ι)
    (t : F) :
    characterEndomorphism D χ (rootGenerator D α t) =
      rootGenerator D α (((χ : ι → Fˣ) α : F) * t) :=
  evaluate_rootGenerator _ _ _ _ α t

theorem characterEndomorphism_one :
    characterEndomorphism D (1 : D.fullRootCharacters F) = MonoidHom.id _ :=
  hom_ext D fun α t => by simp

theorem characterEndomorphism_mul (χ ψ : D.fullRootCharacters F) :
    characterEndomorphism D (χ * ψ) =
      (characterEndomorphism D χ).comp (characterEndomorphism D ψ) :=
  hom_ext D fun α t => by
    simp only [characterEndomorphism_rootGenerator, MonoidHom.comp_apply, Subgroup.coe_mul,
      Pi.mul_apply, Units.val_mul, mul_assoc]

/-- The action of the compatible functions on the full torus-defect quotient by
`x_α(t) ↦ x_α(χ(α) t)`. -/
def characterAction : D.fullRootCharacters F →* MulAut (FullTorusDefectQuotient F D) where
  toFun χ := MonoidHom.toMulEquiv (characterEndomorphism D χ) (characterEndomorphism D χ⁻¹)
    (by rw [← characterEndomorphism_mul, inv_mul_cancel, characterEndomorphism_one])
    (by rw [← characterEndomorphism_mul, mul_inv_cancel, characterEndomorphism_one])
  map_one' := MulEquiv.ext fun g => by
    change characterEndomorphism D 1 g = g
    rw [characterEndomorphism_one, MonoidHom.id_apply]
  map_mul' χ ψ := MulEquiv.ext fun g => by
    change characterEndomorphism D (χ * ψ) g =
      characterEndomorphism D χ (characterEndomorphism D ψ g)
    rw [characterEndomorphism_mul, MonoidHom.comp_apply]

@[simp] theorem characterAction_apply (χ : D.fullRootCharacters F)
    (g : FullTorusDefectQuotient F D) :
    characterAction D χ g = characterEndomorphism D χ g :=
  rfl

@[simp] theorem characterAction_rootGenerator (χ : D.fullRootCharacters F) (α : ι) (t : F) :
    characterAction D χ (rootGenerator D α t) =
      rootGenerator D α (((χ : ι → Fˣ) α : F) * t) :=
  characterEndomorphism_rootGenerator D χ α t

/-- The action on Weyl words: `w_α(a) ↦ w_α(χ(α) a)`. -/
theorem characterAction_weylWord (χ : D.fullRootCharacters F) (α : ι) (a : Fˣ) :
    characterAction D χ (weylWord D α a) = weylWord D α ((χ : ι → Fˣ) α * a) := by
  rw [characterAction_apply, FullTorusDefectQuotient.weylWord,
    SteinbergPresentationData.map_weylWord]
  simp only [characterEndomorphism_rootGenerator]
  exact weylWord_scaleFamily χ.2 (rootGenerator D) α a

/-- In the full torus-defect quotient the action fixes every torus word. -/
theorem characterAction_torusWord (χ : D.fullRootCharacters F) (α : ι) (a : Fˣ) :
    characterAction D χ (torusWord D α a) = torusWord D α a := by
  rw [characterAction_apply, FullTorusDefectQuotient.torusWord,
    SteinbergPresentationData.map_torusWord]
  simp only [characterEndomorphism_rootGenerator]
  exact torusWord_scaleFamily_of_torus (rootGenerator_satisfiesFullSteinbergRelations D).2
    (rootGenerator_satisfiesTorusRelations D) χ.2 α a

/-- An automorphism `σ` of the base of a universal central extension `p` of the full
torus-defect quotient that satisfies `σ(p(x_α(t))) = p(x_α(χ(α) t))` lifts to the action of
`χ`. -/
theorem characterAction_eq_liftAut {p : FullTorusDefectQuotient F D →* G}
    (hp : IsUniversalCentralExtension.{max u v} p) (σ : MulAut G) (χ : D.fullRootCharacters F)
    (hσ : ∀ α t, σ (p (rootGenerator D α t)) =
      p (rootGenerator D α (((χ : ι → Fˣ) α : F) * t))) :
    characterAction D χ = hp.liftAut σ := by
  refine hp.liftAut_unique σ _ fun g => ?_
  have h : p.comp (characterAction D χ).toMonoidHom = σ.toMonoidHom.comp p :=
    hom_ext D fun α t => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, characterAction_rootGenerator,
        hσ]
  exact DFunLike.congr_fun h g

end FullTorusDefectQuotient

/-- The quotient map to the full torus-defect quotient is equivariant. -/
theorem FullSteinbergGroup.toTorusDefectQuotient_characterAction (χ : D.fullRootCharacters F)
    (g : FullSteinbergGroup F D) :
    FullSteinbergGroup.toTorusDefectQuotient D (FullSteinbergGroup.characterAction D χ g) =
      FullTorusDefectQuotient.characterAction D χ
        (FullSteinbergGroup.toTorusDefectQuotient D g) := by
  have h : (FullSteinbergGroup.toTorusDefectQuotient D).comp
      (FullSteinbergGroup.characterEndomorphism D χ) =
      (FullTorusDefectQuotient.characterEndomorphism D χ).comp
        (FullSteinbergGroup.toTorusDefectQuotient D) :=
    FullSteinbergGroup.hom_ext D fun α t => by
      simp only [MonoidHom.comp_apply, FullSteinbergGroup.characterEndomorphism_rootGenerator,
        FullSteinbergGroup.toTorusDefectQuotient_rootGenerator,
        FullTorusDefectQuotient.characterEndomorphism_rootGenerator]
  exact DFunLike.congr_fun h g

end Langlands.Covering.BrylinskiDeligne
