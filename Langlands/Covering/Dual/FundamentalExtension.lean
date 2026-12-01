import Langlands.Covering.Dual.FirstTwist
import Langlands.Covering.Dual.SecondTwist
import Langlands.GroupTheory.ExtensionBaerSum
import Langlands.GroupTheory.ExtensionCentralPushout

/-! # The fundamental extension `E₁ + E₂` and the L-group extension

The first part forms, for a central extension of a group `A` by a group `Z`, a homomorphism of `Z`
into the centre of a group `G` and a homomorphism `ρ : W → A`, the extension of `W` by `G` obtained
by pushing out and then pulling back. The second part forms the Baer sum of the quadratic first
twist and the character-dual second twist of first-twist data and specializes the first part to
it. -/

universe u v w x y

open Langlands.GroupTheory

namespace Langlands.Covering.Dual

section PushoutPullbackExtension

variable {Z : Type u} {E : Type v} {A : Type w} {G : Type x} {W : Type y}
  [Group Z] [Group E] [Group A] [Group G] [Group W]
variable (S : GroupExtension Z E A) (hS : S.inl.range ≤ Subgroup.center E)
  (ζ : Z →* Subgroup.center G) (ρ : W →* A)

/-- The group of pairs `(x, w)` of a point `x` of the pushout of `E` along `ζ` and `w` in `W`
with the same image in `A`. -/
abbrev PushoutPullback : Type _ :=
  Pullback (centralPushoutExtension S hS ζ).rightHom ρ

/-- The extension of `W` by `G` obtained from a central extension of `A` by `Z` by pushing out
along `ζ : Z → Z(G)` and pulling back along `ρ : W → A`. -/
def pushoutPullbackExtension : GroupExtension G (PushoutPullback S hS ζ ρ) W :=
  pullbackExtension (centralPushoutExtension S hS ζ) ρ

/-- The point `(1, w)` of the pushout–pullback extension, for `w` in the kernel of `ρ`. -/
def pushoutPullbackKerSplitting : ρ.ker →* PushoutPullback S hS ζ ρ :=
  pullbackKerLift (centralPushoutExtension S hS ζ).rightHom ρ

@[simp] theorem pushoutPullbackExtension_rightHom_kerSplitting (w : ρ.ker) :
    (pushoutPullbackExtension S hS ζ ρ).rightHom (pushoutPullbackKerSplitting S hS ζ ρ w) = w :=
  rfl

/-- The canonical map from the pullback of `E` along `ρ` to the pushout–pullback extension. -/
def pushoutPullbackOfPullback : Pullback S.rightHom ρ →* PushoutPullback S hS ζ ρ :=
  pullbackLift (centralPushoutExtension S hS ζ).rightHom ρ
    ((centralPushoutFromOld S hS ζ).comp (GroupTheory.pullbackFst S.rightHom ρ))
    (GroupTheory.pullbackSnd S.rightHom ρ)
    (MonoidHom.ext fun z => z.property)

@[simp] theorem pushoutPullbackExtension_rightHom_ofPullback (z : Pullback S.rightHom ρ) :
    (pushoutPullbackExtension S hS ζ ρ).rightHom (pushoutPullbackOfPullback S hS ζ ρ z) = z.1.2 :=
  rfl

/-- On the kernel `Z` of the pullback of `E`, the canonical map to the pushout–pullback extension
is `ζ` followed by the inclusion of `G`. -/
theorem pushoutPullbackOfPullback_inl (c : Z) :
    pushoutPullbackOfPullback S hS ζ ρ ((pullbackExtension S ρ).inl c) =
      (pushoutPullbackExtension S hS ζ ρ).inl (ζ c) := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  exact (DFunLike.congr_fun (centralPushout_agree S hS ζ) c).symm

/-- A splitting of the central extension of `A` gives a splitting of the pushout–pullback
extension: `w ↦ (s(ρ(w)), w)`. -/
def pushoutPullbackSplitting (s : S.Splitting) : (pushoutPullbackExtension S hS ζ ρ).Splitting where
  __ := pullbackLift (centralPushoutExtension S hS ζ).rightHom ρ
    ((centralPushoutFromOld S hS ζ).comp ((s : A →* E).comp ρ)) (MonoidHom.id W)
    (MonoidHom.ext fun w => s.rightHom_splitting (ρ w))
  rightInverse_rightHom _ := rfl

/-- The splitting induced by a splitting of the central extension restricts on the kernel of `ρ`
to the canonical one. -/
theorem pushoutPullbackSplitting_ker (s : S.Splitting) (w : ρ.ker) :
    pushoutPullbackSplitting S hS ζ ρ s w = pushoutPullbackKerSplitting S hS ζ ρ w := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change centralPushoutFromOld S hS ζ (s (ρ w)) = 1
  rw [show ρ (w : W) = 1 from w.property, map_one, map_one]

end PushoutPullbackExtension

namespace FirstTwistData

variable {A : Type u} [CommGroup A] {L : Type v} [AddCommGroup L] [Module ℤ L]
  (D : FirstTwistData A L)

/-- The first twist `E₁`: the extension of `A` by the character group of `L ⧸ M` with cocycle
`c₁(a, b)(y) = h(a, b) ^ Q(y)`. -/
def firstTwist : GroupExtension D.Character D.Extension A where
  inl := D.inclusion
  rightHom := D.projection
  inl_injective := D.inclusion_injective
  range_inl_eq_ker_rightHom := D.range_inclusion_eq_ker_projection
  rightHom_surjective := D.projection_surjective

theorem firstTwist_central : D.firstTwist.inl.range ≤ Subgroup.center D.Extension := by
  rintro _ ⟨χ, rfl⟩
  exact Subgroup.mem_center_iff.mpr fun x => D.mul_inclusion x χ

variable {E : Type w} [CommGroup E] (S : GroupExtension A E (Multiplicative (L ⧸ D.M)))

/-- The second twist `E₂`: the character dual of an abelian extension of `L ⧸ M` by `A`, pulled
back along `a ↦ h(·, a)`. Its points are the pairs `(a, χ)` of `a` in `A` and a character `χ` of
`E` with `χ(i(b)) = h(b, a)`. -/
abbrev secondTwist :
    GroupExtension D.Character (characterPullback S.inl (pairingCharacter D.pairing)) A :=
  secondTwistOfPairing S D.pairing

theorem secondTwist_central :
    (D.secondTwist S).inl.range ≤
      Subgroup.center (characterPullback S.inl (pairingCharacter D.pairing)) :=
  fun x _ => Subgroup.mem_center_iff.mpr fun g => mul_comm g x

/-- The group of the fundamental extension: pairs of a point of `E₁` and a point of `E₂` over the
same element of `A`, modulo the anti-diagonal copy of the character group. -/
abbrev Fundamental : Type _ :=
  BaerSum D.firstTwist (D.secondTwist S) D.firstTwist_central (D.secondTwist_central S)

/-- The fundamental extension `E₁ + E₂` of `A` by the character group of `L ⧸ M`. -/
def fundamentalExtension : GroupExtension D.Character (D.Fundamental S) A :=
  baerSumExtension D.firstTwist (D.secondTwist S) D.firstTwist_central (D.secondTwist_central S)

theorem fundamentalExtension_central :
    (D.fundamentalExtension S).inl.range ≤ Subgroup.center (D.Fundamental S) :=
  baerSumExtension_central D.firstTwist (D.secondTwist S) D.firstTwist_central
    (D.secondTwist_central S)

/-- The class in the fundamental extension of a pair of points of `E₁` and `E₂` over the same
element of `A`. -/
def fundamentalMk (e : D.Extension) (a : A) (χ : Dual.Character E)
    (he : D.projection e = a) (hχ : ∀ b, χ (S.inl b) = D.pairing b a) : D.Fundamental S :=
  baerSumQuotient D.firstTwist (D.secondTwist S) D.firstTwist_central (D.secondTwist_central S)
    ⟨(e, ⟨(a, χ), (mem_characterPullback_pairing S.inl D.pairing a χ).mpr hχ⟩), he⟩

@[simp] theorem fundamentalExtension_rightHom_mk (e : D.Extension) (a : A) (χ : Dual.Character E)
    (he : D.projection e = a) (hχ : ∀ b, χ (S.inl b) = D.pairing b a) :
    (D.fundamentalExtension S).rightHom (D.fundamentalMk S e a χ he hχ) = a :=
  he

/-- Every point of the fundamental extension is the class of a pair. -/
theorem fundamentalMk_surjective (z : D.Fundamental S) :
    ∃ e a χ he hχ, D.fundamentalMk S e a χ he hχ = z := by
  obtain ⟨⟨⟨e, ⟨⟨a, χ⟩, hx⟩⟩, he⟩, rfl⟩ := QuotientGroup.mk'_surjective _ z
  exact ⟨e, a, χ, he, (mem_characterPullback_pairing S.inl D.pairing a χ).mp hx, rfl⟩

theorem fundamentalMk_mul (e e' : D.Extension) (a a' : A) (χ χ' : Dual.Character E)
    (he : D.projection e = a) (hχ : ∀ b, χ (S.inl b) = D.pairing b a)
    (he' : D.projection e' = a') (hχ' : ∀ b, χ' (S.inl b) = D.pairing b a') :
    D.fundamentalMk S e a χ he hχ * D.fundamentalMk S e' a' χ' he' hχ' =
      D.fundamentalMk S (e * e') (a * a') (χ * χ') (by rw [map_mul, he, he'])
        (fun b => by rw [MonoidHom.mul_apply, hχ, hχ', map_mul]) :=
  rfl

/-- The kernel of the fundamental extension in the first coordinate. -/
theorem fundamentalExtension_inl (ψ : D.Character) :
    (D.fundamentalExtension S).inl ψ =
      D.fundamentalMk S (D.inclusion ψ) 1 1 (D.projection_inclusion ψ)
        (fun b => by rw [MonoidHom.one_apply, map_one]) :=
  rfl

/-- Moving a character from the first coordinate to the second does not change the class. -/
theorem fundamentalMk_inclusion_mul (ψ : D.Character) (e : D.Extension) (a : A)
    (χ : Dual.Character E) (he : D.projection e = a) (hχ : ∀ b, χ (S.inl b) = D.pairing b a) :
    D.fundamentalMk S (D.inclusion ψ * e) a χ
        (by rw [map_mul, D.projection_inclusion, one_mul, he]) hχ =
      D.fundamentalMk S e a (ψ.comp S.rightHom * χ) he (fun b => by
        rw [MonoidHom.mul_apply, MonoidHom.comp_apply, S.rightHom_inl, map_one, one_mul, hχ]) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply (mem_baerSumRelation D.firstTwist (D.secondTwist S) D.firstTwist_central
    (D.secondTwist_central S) _).mpr
  refine ⟨ψ, Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_))⟩
  · change D.inclusion ψ = D.inclusion ψ * e / e
    rw [mul_div_cancel_right]
  · change (1 : A)⁻¹ = a / a
    rw [inv_one, div_self']
  · change (ψ.comp S.rightHom)⁻¹ = χ / (ψ.comp S.rightHom * χ)
    refine MonoidHom.ext fun x => ?_
    rw [MonoidHom.inv_apply, MonoidHom.div_apply, MonoidHom.mul_apply, mul_comm,
      div_mul_cancel_left]

theorem fundamentalMk_congr {e e' : D.Extension} {a a' : A} {χ χ' : Dual.Character E}
    (he : D.projection e = a) (hχ : ∀ b, χ (S.inl b) = D.pairing b a)
    (he' : D.projection e' = a') (hχ' : ∀ b, χ' (S.inl b) = D.pairing b a')
    (h₁ : e = e') (h₂ : a = a') (h₃ : χ = χ') :
    D.fundamentalMk S e a χ he hχ = D.fundamentalMk S e' a' χ' he' hχ' := by
  subst h₁ h₂ h₃
  rfl

/-- For a skew pairing the fundamental extension is commutative. -/
theorem fundamental_commute (skew : ∀ a b, D.pairing b a = (D.pairing a b)⁻¹)
    (z z' : D.Fundamental S) : Commute z z' := by
  obtain ⟨e, a, χ, he, hχ, rfl⟩ := D.fundamentalMk_surjective S z
  obtain ⟨e', a', χ', he', hχ', rfl⟩ := D.fundamentalMk_surjective S z'
  let _ := D.extensionCommGroup skew
  change _ * _ = _ * _
  rw [fundamentalMk_mul, fundamentalMk_mul]
  exact D.fundamentalMk_congr S _ _ _ _ (mul_comm e e') (mul_comm a a') (mul_comm χ χ')

/-- A family of extensions `χ̃ a` of the characters `h(·, a)` to `E` whose defect of
multiplicativity is the first-twist cocycle splits the fundamental extension:
`a ↦ [(1, a), (a, χ̃ a)]`. -/
def fundamentalSplitting (χ : A → Dual.Character E) (hχ : ∀ a b, χ a (S.inl b) = D.pairing b a)
    (hmul : ∀ a a', χ (a * a') = (D.c₁ a a').comp S.rightHom * (χ a * χ a')) :
    (D.fundamentalExtension S).Splitting where
  toFun a := D.fundamentalMk S (D.sectionMap a) a (χ a) (D.projection_sectionMap a) (hχ a)
  map_one' := by
    have h1 : χ 1 = 1 := by
      have h := hmul 1 1
      rw [mul_one, map_one, MonoidHom.one_comp] at h
      refine MonoidHom.ext fun x => ?_
      have hx := DFunLike.congr_fun h x
      rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.one_apply, one_mul] at hx
      rw [MonoidHom.one_apply]
      exact mul_eq_left.mp hx.symm
    exact D.fundamentalMk_congr S (e' := 1) (a' := 1) (χ' := 1) _ _ (map_one _)
      (fun b => by rw [MonoidHom.one_apply, map_one]) rfl rfl h1
  map_mul' a a' := by
    rw [fundamentalMk_mul]
    have key := D.fundamentalMk_inclusion_mul S (D.c₁ a a') (D.sectionMap (a * a')) (a * a')
      (χ a * χ a') (D.projection_sectionMap (a * a'))
      (fun b => by rw [MonoidHom.mul_apply, hχ, hχ, map_mul])
    exact (D.fundamentalMk_congr S _ _ _ _ rfl rfl (hmul a a')).trans
      (key.symm.trans (D.fundamentalMk_congr S _ _ _ _ (D.sectionMap_mul a a').symm rfl rfl))
  rightInverse_rightHom _ := rfl

@[simp] theorem fundamentalSplitting_apply (χ : A → Dual.Character E)
    (hχ : ∀ a b, χ a (S.inl b) = D.pairing b a)
    (hmul : ∀ a a', χ (a * a') = (D.c₁ a a').comp S.rightHom * (χ a * χ a')) (a : A) :
    D.fundamentalSplitting S χ hχ hmul a =
      D.fundamentalMk S (D.sectionMap a) a (χ a) (D.projection_sectionMap a) (hχ a) :=
  rfl

section LGroup

variable {G : Type x} [Group G] {W : Type y} [Group W]
  (ζ : D.Character →* Subgroup.center G) (ρ : W →* A)

/-- The L-group extension of `W` by `G` attached to first-twist data, an abelian extension of
`L ⧸ M` by `A`, a homomorphism `ζ` from the character group of `L ⧸ M` to the centre of `G` and a
homomorphism `ρ : W → A`: the fundamental extension pushed out along `ζ` and pulled back
along `ρ`. -/
abbrev lGroupExtension :
    GroupExtension G
      (PushoutPullback (D.fundamentalExtension S) (D.fundamentalExtension_central S) ζ ρ) W :=
  pushoutPullbackExtension (D.fundamentalExtension S) (D.fundamentalExtension_central S) ζ ρ

/-- The canonical splitting of the L-group extension over the kernel of `ρ`. -/
abbrev lGroupKerSplitting :
    ρ.ker →* PushoutPullback (D.fundamentalExtension S) (D.fundamentalExtension_central S) ζ ρ :=
  pushoutPullbackKerSplitting (D.fundamentalExtension S) (D.fundamentalExtension_central S) ζ ρ

end LGroup

end FirstTwistData

end Langlands.Covering.Dual
