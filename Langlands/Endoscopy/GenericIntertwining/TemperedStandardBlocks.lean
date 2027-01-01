import Langlands.Endoscopy.GenericIntertwining.TemperedPairDuality
import Langlands.Endoscopy.GenericIntertwining.ReflectedBlockPairs
import Langlands.Endoscopy.CoTempered.MixedBlockShapeProof

noncomputable section
open scoped Classical ComplexConjugate

namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open ClassicalTits ClassicalWeight Parameter Parameter.LocalKind ClassicalReflection _root_.Matrix
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart

universe u v

/-- Temperedness on the standard weights of the specified Levi. -/
def TemperedStandardBlocks {W : Type u} [Group W] [TopologicalSpace W]
    {k : Kind} {n : ℕ} (L : Levi k n) (X : Weight n → Σ d : ℕ, LRep nonarchimedean W d) :
    Prop := ∀ χ ∈ standardWeights L, TemperedL (X χ).2

namespace TemperedStandardBlocks

section Linear
variable {W : Type u} [Group W] [TopologicalSpace W] {m n : ℕ}

theorem dual {X : LRep nonarchimedean W m} (h : TemperedL X) : TemperedL (dualL X) := by
  apply (IsCompact.image (show IsCompact (closure (Set.range (lWeil X.val))) from h)
    (GeneralLinear.continuous_inverseTranspose m ℂ)).closure_of_subset
  rintro _ ⟨w, rfl⟩
  exact ⟨_, subset_closure (Set.mem_range_self w), rfl⟩

theorem mixed {X : LRep nonarchimedean W m} {Y : LRep nonarchimedean W n}
    (h : TemperedL X) (k : TemperedL Y) : TemperedL (mixedL X Y) :=
  tensorL_tempered h (dual k)

theorem of_embedding {X : LRep nonarchimedean W m} {Y : LRep nonarchimedean W n}
    (h : TemperedL Y) (J : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hi : Function.Injective J)
    (he : ∀ w : W, ∀ v, J ((X.val (w, 1)).val *ᵥ v) = (Y.val (w, 1)).val *ᵥ J v) :
    TemperedL X := by
  obtain ⟨L,hL⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let Q := fun M : Matrix (Fin n) (Fin n) ℂ => LinearMap.toMatrix' L * M * LinearMap.toMatrix' J
  have hQ : Continuous Q := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  apply CoTempered.MixedBlockShape.boundedOnWeil_of_continuous
    (X.val.comp (MonoidHom.inl W SL₂)) (Y.val.comp (MonoidHom.inl W SL₂)) Q hQ h
  intro w
  apply Matrix.mulVec_injective
  funext v
  change (LinearMap.toMatrix' L * (Y.val (w, 1)).val * LinearMap.toMatrix' J) *ᵥ v =
    (X.val (w, 1)).val *ᵥ v
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec, ← he]
  exact LinearMap.congr_fun hL _

theorem square {X : LRep nonarchimedean W m} (h : TemperedL X) (δ : ℂ) :
    TemperedL (squareL δ X) := by
  apply of_embedding (tensorL_tempered h h) (squareInclusion m δ)
    ((flatten m m).injective.comp (Subtype.val_injective.comp (squareCoords m δ).symm.injective))
  intro w v
  obtain ⟨Z,rfl⟩ := (squareCoords m δ).surjective v
  rw [← squareL_act, squareInclusion_apply, squareInclusion_apply]
  exact flatten_tensor (X.val (w, 1)).val (X.val (w, 1)).val Z.val

end Linear

open Tower

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}

set_option maxHeartbeats 800000 in
theorem asai (r : ℕ) (hd : Module.finrank F.Carrier E.field = 2) (w : base F)
    (hw : w ∉ sub F E) {X : LRep nonarchimedean (weilSubgroup F E) m} (h : TemperedL X) :
    TemperedL (asaiL r hd w hw X) := by
  let T := (asaiL r hd w hw X).val.comp (MonoidHom.inl (base F) SL₂)
  let C := closure (Set.range (lWeil X.val))
  have hc : IsCompact C := h
  let D := tensorGL (m := m) (n := m) '' (C ×ˢ C)
  have hD : IsCompact D := (hc.prod hc).image continuous_tensorGL
  have hi := (index_sub F E).trans hd
  let _ := Subgroup.normal_of_index_eq_two hi
  let c := MulAut.conjNormal (H := sub F E) w
  let ι := nestedWeilEquiv F (baseExtension F) E bot_le
  have inside (u : sub F E) : T u.val ∈ D := by
    refine ⟨(X.val (ι u, 1), X.val (ι (c u), 1)), ⟨subset_closure ⟨ι u, rfl⟩,
      subset_closure ⟨ι (c u), rfl⟩⟩, ?_⟩
    apply Units.ext
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨Z,rfl⟩ := (flatten m m).surjective v
    change _ = ((asaiL r hd w hw X).val (u.val, 1)).val *ᵥ flatten m m Z
    rw [← asaiL_act]
    unfold Unitary.asai
    split
    · rw [flatten_tensor]
      have e : (w,(1:SL₂)) * (u.val, (1:SL₂)) * (w,1)⁻¹ = ((c u).val, (1:SL₂)) := by
        apply Prod.ext
        · rfl
        · simp
      have he (hp) : Tower.project F E ⟨(w,(1:SL₂)) * (u.val, 1) * (w,1)⁻¹,hp⟩ =
          (ι (c u),1) := congrArg (Tower.project F E)
            (show _ = (⟨((c u).val,1),(c u).property⟩ : langlands F E) from Subtype.ext e)
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, he]
      rfl
    · rename_i hn
      exact False.elim (hn u.property)
  change IsCompact (closure (Set.range T))
  refine (hD.union (hD.image (continuous_const.mul continuous_id :
    Continuous fun x => T w * x))).closure_of_subset ?_
  rintro _ ⟨g, rfl⟩
  by_cases hg : g ∈ sub F E
  · exact Or.inl (inside ⟨g, hg⟩)
  have hu : w⁻¹ * g ∈ sub F E := (Subgroup.mul_mem_iff_of_index_two hi).mpr (by
    simp [hw, hg])
  refine Or.inr ⟨T (w⁻¹ * g), inside ⟨_, hu⟩, ?_⟩
  change T w * T (w⁻¹ * g) = T g
  rw [← map_mul, mul_inv_cancel_left]

end TemperedStandardBlocks

namespace ConjugatePairEquiv

open WeilDeligneRepresentation

section Induction
variable {G : Type u} [Group G] {ν : G →* ℂˣ}
    (S : Subgroup G) [S.FiniteIndex]
    {A B : WeilDeligneRepresentation.{0,u,v} ℂ S (ν.comp S.subtype)}

set_option backward.isDefEq.respectTransparency false in
private def onSections (e : ConjugatePairEquiv A B) (x : induce S A) : induce S B :=
  ⟨fun g => e.equiv (x.val g), fun s g =>
    (congrArg e.equiv (x.property s g)).trans (e.action s (x.val g))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise transport commutes with norm-scaled monodromy for a real norm. -/
def induction (hn : ∀ g, conj (ν g : ℂ) = ν g) (e : ConjugatePairEquiv A B) :
    ConjugatePairEquiv (induce S A) (induce S B) where
  equiv := {
    toFun := onSections S e
    invFun := onSections S e.symm
    left_inv := by
      intro x
      apply Subtype.ext
      funext g
      exact e.equiv.symm_apply_apply (x.val g)
    right_inv := by
      intro x
      apply Subtype.ext
      funext g
      exact e.equiv.apply_symm_apply (x.val g)
    map_add' := by
      intro x y
      apply Subtype.ext
      funext g
      exact map_add e.equiv (x.val g) (y.val g)
    map_smul' := by
      intro c x
      apply Subtype.ext
      funext g
      exact map_smulₛₗ e.equiv c (x.val g) }
  action _ _ := rfl
  monodromy x := by
    apply Subtype.ext
    funext g
    change e.equiv ((ν g : ℂ) • A.monodromy (x.val g)) =
      (ν g : ℂ) • B.monodromy (e.equiv (x.val g))
    rw [map_smulₛₗ, hn, e.monodromy]

end Induction

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E D : Extension F}

def inducedDual (h : E.field ≤ D.field) {A : Pair.{u,v} F D}
    (e : ConjugatePairEquiv A A.dual) :
    ConjugatePairEquiv (inducedPair F E D h A) (inducedPair F E D h A).dual := by
  let ι := (nestedWeilEquiv F E D h).toMonoidHom
  let S := (weilSubgroup F D).subgroupOf (weilSubgroup F E)
  let ν := (normCharacter F E).toMonoidHom
  let A' := WeilDeligneRepresentation.restrict ι A
  let e' : ConjugatePairEquiv A' A'.dual := ⟨e.equiv, fun s => e.action (ι s), e.monodromy⟩
  have hn : ∀ g, conj (ν g : ℂ) = ν g := by
    intro g
    change conj (normCharacter F E g : ℂ) = normCharacter F E g
    simp [normCharacter_apply]
  exact (induction (ν := ν) S hn e').trans (PairInduction.dualInduction (ν := ν) S A')

end ConjugatePairEquiv

open Tower

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {k : Kind} {n : ℕ} {L : Levi k n} {pair : Weight n → Pair.{u,v} F (baseExtension F)}

theorem BlockPairs.conjugateDual {X : Weight n → Σ d : ℕ, LRep nonarchimedean (base F) d}
    (h : BlockPairs L X pair) (ht : TemperedStandardBlocks L X)
    (β : Weight n) (hb : β ∈ restrictedCoroots L) (hn : β ≠ 0) :
    Nonempty (ConjugatePairEquiv (pair β) (pair β).dual) := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨a, b, ha, hB, rfl⟩ := exists_sub_of_mem_coroots hr
  rw [map_sub] at hn ⊢
  have hm : restrict L a - restrict L b ∈ restrictedCoroots L :=
    Finset.mem_image.mpr ⟨_, hr, map_sub _ _ _⟩
  have h₁ := restrict_mem_standardWeights L ha
  have h₂ := restrict_mem_standardWeights L hB
  obtain ⟨hu, hv⟩ := h _ h₁ _ h₂ hn hm
  by_cases hp : restrict L b = -restrict L a
  · obtain ⟨i⟩ := hv hp
    obtain ⟨e⟩ := ConjugatePairEquiv.artin_of_tempered.{u,v}
      (TemperedStandardBlocks.square (ht _ h₁) (squareSign k))
    exact ⟨e.pullback i⟩
  · obtain ⟨i⟩ := hu hp
    obtain ⟨e⟩ := ConjugatePairEquiv.artin_of_tempered.{u,v}
      (TemperedStandardBlocks.mixed (ht _ h₁) (ht _ h₂))
    exact ⟨e.pullback i⟩

theorem UnitaryBlockPairs.conjugateDual {D : Extension F}
    {hd : Module.finrank F.Carrier D.field = 2} {s : base F} {hs : s ∉ sub F D} {r : ℕ}
    {X : Weight n → Σ d : ℕ, LRep nonarchimedean (weilSubgroup F D) d}
    (h : UnitaryBlockPairs hd s hs r L X pair) (ht : TemperedStandardBlocks L X)
    (β : Weight n) (hb : β ∈ restrictedCoroots L) (hn : β ≠ 0) :
    Nonempty (ConjugatePairEquiv (pair β) (pair β).dual) := by
  obtain ⟨d, hr, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨a, b, ha, hB, rfl⟩ := exists_sub_of_mem_coroots hr
  rw [map_sub] at hn ⊢
  have hm : restrict L a - restrict L b ∈ restrictedCoroots L :=
    Finset.mem_image.mpr ⟨_, hr, map_sub _ _ _⟩
  have h₁ := restrict_mem_standardWeights L ha
  have h₂ := restrict_mem_standardWeights L hB
  obtain ⟨hu, hv⟩ := h _ h₁ _ h₂ hn hm
  by_cases hp : restrict L b = -restrict L a
  · obtain ⟨i⟩ := hv hp
    obtain ⟨e⟩ := ConjugatePairEquiv.artin_of_tempered.{u,v}
      (TemperedStandardBlocks.asai r hd s hs (ht _ h₁))
    exact ⟨e.pullback i⟩
  · obtain ⟨i⟩ := hu hp
    obtain ⟨e⟩ := ConjugatePairEquiv.artin_of_tempered.{u,v}
      (TemperedStandardBlocks.mixed (ht _ h₁) (ht _ h₂))
    exact ⟨(e.inducedDual (E := baseExtension F) bot_le).pullback i⟩

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
