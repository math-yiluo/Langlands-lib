import Langlands.Covering.Dual.FirstTwistQuotient
import Langlands.Covering.Dual.FundamentalExtension
import Langlands.GroupTheory.ExtensionFunctoriality

/-! # The global fundamental extension and its comparison with the local ones

For first-twist data on a commutative group `A` whose pairing is skew and trivial on a subgroup
`R`, the quotient of the quadratic first twist by the lifted copy of `R` is an extension of
`A ⧸ R`. This file forms its Baer sum with the character-dual second twist over `A ⧸ R`, the
resulting L-group extension, and the maps to them from the fundamental extension and the L-group
extension of the first-twist data pulled back along a homomorphism `φ : A_v → A`. -/

universe u v w x y

open Langlands.GroupTheory

namespace Langlands.Covering.Dual

section PushoutPullbackMap

variable {Z E A G W Z' E' A' W' : Type*} [Group Z] [Group E] [Group A] [Group G] [Group W]
  [Group Z'] [Group E'] [Group A'] [Group W']
variable (S : GroupExtension Z E A) (hS : S.inl.range ≤ Subgroup.center E)
  (ζ : Z →* Subgroup.center G) (ρ : W →* A)
  (S' : GroupExtension Z' E' A') (hS' : S'.inl.range ≤ Subgroup.center E')
  (ζ' : Z' →* Subgroup.center G) (ρ' : W' →* A')
  (f : E →* E') (α : Z →* Z') (β : A →* A') (ι : W →* W')
  (hinl : ∀ z, f (S.inl z) = S'.inl (α z)) (hright : ∀ e, S'.rightHom (f e) = β (S.rightHom e))
  (hζ : ∀ z, ζ' (α z) = ζ z) (hρ : ∀ w, ρ' (ι w) = β (ρ w))

/-- The map of pushout–pullback extensions with the same kernel `G` induced by a homomorphism of
central extensions `f` over `β : A → A'`, restricting to `α : Z → Z'` with `ζ' ∘ α = ζ`, and a
homomorphism `ι : W → W'` with `ρ' ∘ ι = β ∘ ρ`. -/
def pushoutPullbackMap : PushoutPullback S hS ζ ρ →* PushoutPullback S' hS' ζ' ρ' :=
  pullbackMap (centralPushoutExtension S hS ζ).rightHom ρ
    (centralPushoutExtension S' hS' ζ').rightHom ρ'
    (centralPushoutMap S hS ζ S' hS' ζ' f α (MonoidHom.id G) hinl
      (fun z => congrArg Subtype.val (hζ z).symm)) ι β
    (centralPushoutMap_rightHom S hS ζ S' hS' ζ' f α (MonoidHom.id G) hinl
      (fun z => congrArg Subtype.val (hζ z).symm) β hright) hρ

/-- The map of pushout–pullback extensions is the identity on the kernel `G`. -/
theorem pushoutPullbackMap_inl (g : G) :
    pushoutPullbackMap S hS ζ ρ S' hS' ζ' ρ' f α β ι hinl hright hζ hρ
        ((pushoutPullbackExtension S hS ζ ρ).inl g) =
      (pushoutPullbackExtension S' hS' ζ' ρ').inl g :=
  pullbackMap_inl ρ ρ' _ ι β hρ _ _ (MonoidHom.id G) _
    (centralPushoutMap_inl S hS ζ S' hS' ζ' f α (MonoidHom.id G) hinl
      (fun z => congrArg Subtype.val (hζ z).symm)) g

/-- The map of pushout–pullback extensions covers `ι`. -/
@[simp] theorem pushoutPullbackMap_rightHom (x : PushoutPullback S hS ζ ρ) :
    (pushoutPullbackExtension S' hS' ζ' ρ').rightHom
        (pushoutPullbackMap S hS ζ ρ S' hS' ζ' ρ' f α β ι hinl hright hζ hρ x) =
      ι ((pushoutPullbackExtension S hS ζ ρ).rightHom x) :=
  rfl

/-- The map of pushout–pullback extensions carries the canonical splitting over the kernel of
`ρ` to the canonical splitting over the kernel of `ρ'`. -/
theorem pushoutPullbackMap_kerSplitting (w : ρ.ker) :
    pushoutPullbackMap S hS ζ ρ S' hS' ζ' ρ' f α β ι hinl hright hζ hρ
        (pushoutPullbackKerSplitting S hS ζ ρ w) =
      pushoutPullbackKerSplitting S' hS' ζ' ρ' ⟨ι w, pullbackMap_mem_ker ρ ρ' ι β hρ w⟩ :=
  pullbackMap_kerLift _ ρ _ ρ' _ ι β _ hρ w

end PushoutPullbackMap

namespace FirstTwistData

attribute [local instance] trivialAction

variable {A : Type u} [CommGroup A] {L : Type v} [AddCommGroup L] [Module ℤ L]
  (D : FirstTwistData A L)

section Comap

variable {A' : Type w} [CommGroup A'] (φ : A' →* A)

/-- First-twist data pulled back along a homomorphism `φ : A' → A`: the same degree, quadratic
form and sublattice, with the pairing `(a, b) ↦ h(φ a, φ b)`. -/
@[reducible] def comap : FirstTwistData A' L where
  n := D.n
  n_pos := D.n_pos
  Q := D.Q
  M := D.M
  polar_dvd := D.polar_dvd
  value_dvd := D.value_dvd
  pairing := (D.pairing.compl₂ φ).comp φ
  pairing_pow := fun a b => D.pairing_pow (φ a) (φ b)

@[simp] theorem comap_pairing (a b : A') : (D.comap φ).pairing a b = D.pairing (φ a) (φ b) :=
  rfl

/-- The homomorphism `(χ, a) ↦ (χ, φ a)` from the first twist of the pulled-back data to the
first twist of the original data. -/
def comapExtension : (D.comap φ).Extension →* D.Extension where
  toFun x := ⟨x.left, φ x.right⟩
  map_one' := NormalizedTwoCocycle.Extension.ext rfl (map_one φ)
  map_mul' x y := NormalizedTwoCocycle.Extension.ext rfl (map_mul φ x.right y.right)

@[simp] theorem comapExtension_left (x : (D.comap φ).Extension) :
    (D.comapExtension φ x).left = x.left :=
  rfl

@[simp] theorem comapExtension_right (x : (D.comap φ).Extension) :
    (D.comapExtension φ x).right = φ x.right :=
  rfl

theorem comapExtension_inclusion (ψ : D.Character) :
    D.comapExtension φ ((D.comap φ).inclusion ψ) = D.inclusion ψ :=
  NormalizedTwoCocycle.Extension.ext rfl (map_one φ)

@[simp] theorem projection_comapExtension (x : (D.comap φ).Extension) :
    D.projection (D.comapExtension φ x) = φ ((D.comap φ).projection x) :=
  rfl

@[simp] theorem comapExtension_sectionMap (a : A') :
    D.comapExtension φ ((D.comap φ).sectionMap a) = D.sectionMap (φ a) :=
  rfl

end Comap

section Global

variable (R : Subgroup A) (trivial : ∀ r s : R, D.pairing (r : A) (s : A) = 1)
  (skew : ∀ a b : A, D.pairing b a = (D.pairing a b)⁻¹)

/-- The global first twist `E₁`: the quotient of the quadratic first twist by the lifted copy of
`R`, as an extension of `A ⧸ R` by the character group of `L ⧸ M`. -/
def quotientFirstTwist :
    GroupExtension D.Character (D.QuotientExtension R trivial skew) (A ⧸ R) where
  inl := D.quotientInclusion R trivial skew
  rightHom := D.quotientProjection R trivial skew
  inl_injective := D.quotientInclusion_injective R trivial skew
  range_inl_eq_ker_rightHom := (D.quotientProjection_ker_eq_range R trivial skew).symm
  rightHom_surjective := D.quotientProjection_surjective R trivial skew

theorem quotientFirstTwist_central :
    (D.quotientFirstTwist R trivial skew).inl.range ≤
      Subgroup.center (D.QuotientExtension R trivial skew) :=
  fun x _ => Subgroup.mem_center_iff.mpr fun g => mul_comm g x

variable {K : Type w} [CommGroup K] (j : K →* A) (hj : ∀ b, j b ∈ R)

/-- The pairing `(b, [a]) ↦ h(j b, a)` of `K` with `A ⧸ R`, for a homomorphism `j : K → A` with
values in the subgroup `R` on which the pairing `h` is trivial. -/
def quotientPairing : K →* (A ⧸ R) →* ℂˣ where
  toFun b := QuotientGroup.lift R (D.pairing (j b))
    (fun r hr => MonoidHom.mem_ker.mpr (trivial ⟨j b, hj b⟩ ⟨r, hr⟩))
  map_one' := MonoidHom.ext fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective R q
    change D.pairing (j 1) a = 1
    rw [map_one, map_one, MonoidHom.one_apply]
  map_mul' b b' := MonoidHom.ext fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective R q
    change D.pairing (j (b * b')) a = D.pairing (j b) a * D.pairing (j b') a
    rw [map_mul, map_mul, MonoidHom.mul_apply]

@[simp] theorem quotientPairing_mk (b : K) (a : A) :
    D.quotientPairing R trivial j hj b (QuotientGroup.mk' R a) = D.pairing (j b) a :=
  rfl

variable {E : Type x} [CommGroup E] (S : GroupExtension K E (Multiplicative (L ⧸ D.M)))

/-- The global second twist `E₂`: the character dual of an abelian extension of `L ⧸ M` by `K`,
pulled back along `[a] ↦ h(j ·, a)`. Its points are the pairs `([a], χ)` of a class in `A ⧸ R`
and a character `χ` of `E` with `χ(i(b)) = h(j b, a)`. -/
abbrev globalSecondTwist :
    GroupExtension D.Character
      (characterPullback S.inl (pairingCharacter (D.quotientPairing R trivial j hj))) (A ⧸ R) :=
  secondTwistOfPairing S (D.quotientPairing R trivial j hj)

theorem globalSecondTwist_central :
    (D.globalSecondTwist R trivial j hj S).inl.range ≤
      Subgroup.center
        (characterPullback S.inl (pairingCharacter (D.quotientPairing R trivial j hj))) :=
  fun x _ => Subgroup.mem_center_iff.mpr fun g => mul_comm g x

/-- The group of the global fundamental extension: pairs of a point of the global `E₁` and a
point of the global `E₂` over the same class in `A ⧸ R`, modulo the anti-diagonal copy of the
character group. -/
abbrev GlobalFundamental : Type _ :=
  BaerSum (D.quotientFirstTwist R trivial skew) (D.globalSecondTwist R trivial j hj S)
    (D.quotientFirstTwist_central R trivial skew) (D.globalSecondTwist_central R trivial j hj S)

/-- The global fundamental extension `E₁ + E₂` of `A ⧸ R` by the character group of `L ⧸ M`. -/
def globalFundamentalExtension :
    GroupExtension D.Character (D.GlobalFundamental R trivial skew j hj S) (A ⧸ R) :=
  baerSumExtension (D.quotientFirstTwist R trivial skew) (D.globalSecondTwist R trivial j hj S)
    (D.quotientFirstTwist_central R trivial skew) (D.globalSecondTwist_central R trivial j hj S)

theorem globalFundamentalExtension_central :
    (D.globalFundamentalExtension R trivial skew j hj S).inl.range ≤
      Subgroup.center (D.GlobalFundamental R trivial skew j hj S) :=
  baerSumExtension_central (D.quotientFirstTwist R trivial skew)
    (D.globalSecondTwist R trivial j hj S) (D.quotientFirstTwist_central R trivial skew)
    (D.globalSecondTwist_central R trivial j hj S)

/-- The global fundamental extension is commutative. -/
theorem globalFundamental_commute (z z' : D.GlobalFundamental R trivial skew j hj S) :
    Commute z z' :=
  baerSum_commute (D.quotientFirstTwist R trivial skew) (D.globalSecondTwist R trivial j hj S)
    (D.quotientFirstTwist_central R trivial skew) (D.globalSecondTwist_central R trivial j hj S)
    (fun x y => mul_comm x y) (fun x y => mul_comm x y) z z'

/-- The class in the global fundamental extension of a point `e` of the first twist over `a` and
a character `χ` of `E` with `χ(i(b)) = h(j b, a)`. -/
def globalFundamentalMk (e : D.Extension) (a : A) (χ : Dual.Character E)
    (he : D.projection e = a) (hχ : ∀ b, χ (S.inl b) = D.pairing (j b) a) :
    D.GlobalFundamental R trivial skew j hj S :=
  baerSumQuotient (D.quotientFirstTwist R trivial skew) (D.globalSecondTwist R trivial j hj S)
    (D.quotientFirstTwist_central R trivial skew) (D.globalSecondTwist_central R trivial j hj S)
    ⟨(D.quotientMap R trivial skew e,
      ⟨(QuotientGroup.mk' R a, χ),
        (mem_characterPullback_pairing S.inl (D.quotientPairing R trivial j hj)
          (QuotientGroup.mk' R a) χ).mpr hχ⟩),
      congrArg (QuotientGroup.mk' R) he⟩

@[simp] theorem globalFundamentalExtension_rightHom_mk (e : D.Extension) (a : A)
    (χ : Dual.Character E) (he : D.projection e = a)
    (hχ : ∀ b, χ (S.inl b) = D.pairing (j b) a) :
    (D.globalFundamentalExtension R trivial skew j hj S).rightHom
        (D.globalFundamentalMk R trivial skew j hj S e a χ he hχ) =
      QuotientGroup.mk' R a :=
  congrArg (QuotientGroup.mk' R) he

/-- Every point of the global fundamental extension is the class of a pair. -/
theorem globalFundamentalMk_surjective (z : D.GlobalFundamental R trivial skew j hj S) :
    ∃ e a χ he hχ, D.globalFundamentalMk R trivial skew j hj S e a χ he hχ = z := by
  obtain ⟨⟨⟨q, ⟨⟨c, χ⟩, hx⟩⟩, hq⟩, rfl⟩ := QuotientGroup.mk'_surjective _ z
  obtain ⟨e, rfl⟩ := D.quotientMap_surjective R trivial skew q
  have hc : QuotientGroup.mk' R (D.projection e) = c := hq
  subst hc
  exact ⟨e, D.projection e, χ, rfl,
    (mem_characterPullback_pairing S.inl (D.quotientPairing R trivial j hj) _ χ).mp hx, rfl⟩

theorem globalFundamentalMk_mul (e e' : D.Extension) (a a' : A) (χ χ' : Dual.Character E)
    (he : D.projection e = a) (hχ : ∀ b, χ (S.inl b) = D.pairing (j b) a)
    (he' : D.projection e' = a') (hχ' : ∀ b, χ' (S.inl b) = D.pairing (j b) a') :
    D.globalFundamentalMk R trivial skew j hj S e a χ he hχ *
        D.globalFundamentalMk R trivial skew j hj S e' a' χ' he' hχ' =
      D.globalFundamentalMk R trivial skew j hj S (e * e') (a * a') (χ * χ')
        (by rw [map_mul, he, he'])
        (fun b => by rw [MonoidHom.mul_apply, hχ, hχ', map_mul]) := by
  refine congrArg (baerSumQuotient (D.quotientFirstTwist R trivial skew)
    (D.globalSecondTwist R trivial j hj S) (D.quotientFirstTwist_central R trivial skew)
    (D.globalSecondTwist_central R trivial j hj S)) (Subtype.ext (Prod.ext ?_ rfl))
  exact (map_mul (D.quotientMap R trivial skew) e e').symm

theorem globalFundamentalMk_congr {e e' : D.Extension} {a a' : A} {χ χ' : Dual.Character E}
    (he : D.projection e = a) (hχ : ∀ b, χ (S.inl b) = D.pairing (j b) a)
    (he' : D.projection e' = a') (hχ' : ∀ b, χ' (S.inl b) = D.pairing (j b) a')
    (h₁ : e = e') (h₂ : a = a') (h₃ : χ = χ') :
    D.globalFundamentalMk R trivial skew j hj S e a χ he hχ =
      D.globalFundamentalMk R trivial skew j hj S e' a' χ' he' hχ' := by
  subst h₁ h₂ h₃
  rfl

/-- Moving a character from the first coordinate to the second does not change the class. -/
theorem globalFundamentalMk_inclusion_mul (ψ : D.Character) (e : D.Extension) (a : A)
    (χ : Dual.Character E) (he : D.projection e = a)
    (hχ : ∀ b, χ (S.inl b) = D.pairing (j b) a) :
    D.globalFundamentalMk R trivial skew j hj S (D.inclusion ψ * e) a χ
        (by rw [map_mul, D.projection_inclusion, one_mul, he]) hχ =
      D.globalFundamentalMk R trivial skew j hj S e a (ψ.comp S.rightHom * χ) he (fun b => by
        rw [MonoidHom.mul_apply, MonoidHom.comp_apply, S.rightHom_inl, map_one, one_mul, hχ]) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply (mem_baerSumRelation (D.quotientFirstTwist R trivial skew)
    (D.globalSecondTwist R trivial j hj S) (D.quotientFirstTwist_central R trivial skew)
    (D.globalSecondTwist_central R trivial j hj S) _).mpr
  refine ⟨ψ, Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_))⟩
  · change D.quotientMap R trivial skew (D.inclusion ψ) =
      D.quotientMap R trivial skew (D.inclusion ψ * e) / D.quotientMap R trivial skew e
    rw [map_mul, mul_div_cancel_right]
  · change (1 : A ⧸ R)⁻¹ = QuotientGroup.mk' R a / QuotientGroup.mk' R a
    rw [inv_one, div_self']
  · change (ψ.comp S.rightHom)⁻¹ = χ / (ψ.comp S.rightHom * χ)
    refine MonoidHom.ext fun x => ?_
    rw [MonoidHom.inv_apply, MonoidHom.div_apply, MonoidHom.mul_apply, mul_comm,
      div_mul_cancel_left]

/-- The pair given by the image of `(1, r)` and `([r], 1)` represents the identity for `r ∈ R`. -/
theorem globalFundamentalMk_sectionMap_eq_one (r : A) (hr : r ∈ R) (χ : Dual.Character E)
    (hχ : ∀ b, χ (S.inl b) = D.pairing (j b) r) (h1 : χ = 1) :
    D.globalFundamentalMk R trivial skew j hj S (D.sectionMap r) r χ (D.projection_sectionMap r)
      hχ = 1 := by
  have hq : D.quotientMap R trivial skew (D.sectionMap r) = 1 :=
    (D.quotientMap_eq_one_iff R trivial skew _).mpr ⟨⟨r, hr⟩, rfl⟩
  have hm : QuotientGroup.mk' R r = 1 := (QuotientGroup.eq_one_iff r).mpr hr
  refine (congrArg (baerSumQuotient (D.quotientFirstTwist R trivial skew)
    (D.globalSecondTwist R trivial j hj S) (D.quotientFirstTwist_central R trivial skew)
    (D.globalSecondTwist_central R trivial j hj S))
    (Subtype.ext (Prod.ext hq (Subtype.ext (Prod.ext hm h1))))).trans (map_one _)

/-- A family of extensions `χ̃ a` of the characters `h(j ·, a)` to `E`, trivial for `a` in `R`,
whose defect of multiplicativity is the first-twist cocycle splits the global fundamental
extension. The class `[a]` maps to the class of the image of `(1, a)` paired with `([a], χ̃ a)`. -/
def globalFundamentalSplitting (χ : A → Dual.Character E)
    (hχ : ∀ a b, χ a (S.inl b) = D.pairing (j b) a)
    (hmul : ∀ a a', χ (a * a') = (D.c₁ a a').comp S.rightHom * (χ a * χ a'))
    (hR : ∀ r ∈ R, χ r = 1) :
    (D.globalFundamentalExtension R trivial skew j hj S).Splitting where
  __ := QuotientGroup.lift R
    ({ toFun := fun a => D.globalFundamentalMk R trivial skew j hj S (D.sectionMap a) a (χ a)
        (D.projection_sectionMap a) (hχ a)
       map_one' := D.globalFundamentalMk_sectionMap_eq_one R trivial skew j hj S 1 R.one_mem
        (χ 1) (hχ 1) (hR 1 R.one_mem)
       map_mul' := fun a a' => by
        rw [globalFundamentalMk_mul]
        have key := D.globalFundamentalMk_inclusion_mul R trivial skew j hj S (D.c₁ a a')
          (D.sectionMap (a * a')) (a * a') (χ a * χ a') (D.projection_sectionMap (a * a'))
          (fun b => by rw [MonoidHom.mul_apply, hχ, hχ, map_mul])
        exact (D.globalFundamentalMk_congr R trivial skew j hj S _ _ _ _ rfl rfl
          (hmul a a')).trans (key.symm.trans (D.globalFundamentalMk_congr R trivial skew j hj S
            _ _ _ _ (D.sectionMap_mul a a').symm rfl rfl)) } :
      A →* D.GlobalFundamental R trivial skew j hj S)
    (fun r hr => MonoidHom.mem_ker.mpr
      (D.globalFundamentalMk_sectionMap_eq_one R trivial skew j hj S r hr (χ r) (hχ r) (hR r hr)))
  rightInverse_rightHom q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective R q
    rfl

@[simp] theorem globalFundamentalSplitting_mk (χ : A → Dual.Character E)
    (hχ : ∀ a b, χ a (S.inl b) = D.pairing (j b) a)
    (hmul : ∀ a a', χ (a * a') = (D.c₁ a a').comp S.rightHom * (χ a * χ a'))
    (hR : ∀ r ∈ R, χ r = 1) (a : A) :
    D.globalFundamentalSplitting R trivial skew j hj S χ hχ hmul hR (QuotientGroup.mk' R a) =
      D.globalFundamentalMk R trivial skew j hj S (D.sectionMap a) a (χ a)
        (D.projection_sectionMap a) (hχ a) :=
  rfl

section LGroup

variable {G : Type y} [Group G] {W : Type*} [Group W]
  (ζ : D.Character →* Subgroup.center G) (ρ : W →* A ⧸ R)

/-- The global L-group extension of `W` by `G`: the global fundamental extension pushed out along
a homomorphism `ζ` from the character group of `L ⧸ M` to the centre of `G` and pulled back along
`ρ : W → A ⧸ R`. -/
abbrev globalLGroupExtension :
    GroupExtension G
      (PushoutPullback (D.globalFundamentalExtension R trivial skew j hj S)
        (D.globalFundamentalExtension_central R trivial skew j hj S) ζ ρ) W :=
  pushoutPullbackExtension (D.globalFundamentalExtension R trivial skew j hj S)
    (D.globalFundamentalExtension_central R trivial skew j hj S) ζ ρ

/-- The canonical splitting of the global L-group extension over the kernel of `ρ`. -/
abbrev globalLGroupKerSplitting :
    ρ.ker →* PushoutPullback (D.globalFundamentalExtension R trivial skew j hj S)
      (D.globalFundamentalExtension_central R trivial skew j hj S) ζ ρ :=
  pushoutPullbackKerSplitting (D.globalFundamentalExtension R trivial skew j hj S)
    (D.globalFundamentalExtension_central R trivial skew j hj S) ζ ρ

@[simp] theorem globalLGroupExtension_rightHom_kerSplitting (w : ρ.ker) :
    (D.globalLGroupExtension R trivial skew j hj S ζ ρ).rightHom
      (D.globalLGroupKerSplitting R trivial skew j hj S ζ ρ w) = w :=
  rfl

end LGroup

section LocalGlobal

variable {Av : Type*} [CommGroup Av] (φ : Av →* A) {Ev : Type*} [CommGroup Ev]
  (Sv : GroupExtension Av Ev (Multiplicative (L ⧸ D.M)))
  (κ : K →* Av) (g : E →* Ev)
  (hinl : ∀ b, g (S.inl b) = Sv.inl (κ b)) (hright : ∀ e, Sv.rightHom (g e) = S.rightHom e)
  (hκ : ∀ b a, D.pairing (j b) (φ a) = D.pairing (φ (κ b)) (φ a))

/-- The map `(a, χ) ↦ ([φ a], χ ∘ g)` from the second twist of the pulled-back data, formed with
an extension `E_v` of `L ⧸ M` by `A_v`, to the global second twist, for a homomorphism
`g : E → E_v` over `L ⧸ M` that restricts to `κ : K → A_v` on the kernels. -/
def secondTwistLocalGlobal :
    characterPullback Sv.inl (pairingCharacter (D.comap φ).pairing) →*
      characterPullback S.inl (pairingCharacter (D.quotientPairing R trivial j hj)) :=
  ((((QuotientGroup.mk' R).comp φ).prodMap (precompose g)).comp
      (characterPullback Sv.inl (pairingCharacter (D.comap φ).pairing)).subtype).codRestrict
    (characterPullback S.inl (pairingCharacter (D.quotientPairing R trivial j hj))) (by
      rintro ⟨⟨a, χ⟩, hx⟩
      have hχ := (mem_characterPullback_pairing Sv.inl (D.comap φ).pairing a χ).mp hx
      apply (mem_characterPullback_pairing S.inl (D.quotientPairing R trivial j hj) _ _).mpr
      intro b
      change χ (g (S.inl b)) = D.pairing (j b) (φ a)
      rw [hinl, hχ]
      exact (hκ b a).symm)

@[simp] theorem secondTwistLocalGlobal_val
    (x : characterPullback Sv.inl (pairingCharacter (D.comap φ).pairing)) :
    (D.secondTwistLocalGlobal R trivial j hj S φ Sv κ g hinl hκ x).val =
      (QuotientGroup.mk' R (φ x.val.1), x.val.2.comp g) :=
  rfl

/-- The map from the fundamental extension of the pulled-back data to the global fundamental
extension: the class of `(e, (a, χ))` goes to the class of `([φ_* e], ([φ a], χ ∘ g))`. -/
def fundamentalLocalGlobal :
    (D.comap φ).Fundamental Sv →* D.GlobalFundamental R trivial skew j hj S :=
  baerSumMap (D.comap φ).firstTwist ((D.comap φ).secondTwist Sv) (D.comap φ).firstTwist_central
    ((D.comap φ).secondTwist_central Sv)
    (D.quotientFirstTwist R trivial skew) (D.globalSecondTwist R trivial j hj S)
    (D.quotientFirstTwist_central R trivial skew) (D.globalSecondTwist_central R trivial j hj S)
    ((D.quotientMap R trivial skew).comp (D.comapExtension φ))
    (D.secondTwistLocalGlobal R trivial j hj S φ Sv κ g hinl hκ)
    (MonoidHom.id D.Character) ((QuotientGroup.mk' R).comp φ)
    (fun ψ => congrArg (D.quotientMap R trivial skew) (D.comapExtension_inclusion φ ψ))
    (fun ψ => Subtype.ext (Prod.ext
      (by
        change QuotientGroup.mk' R (φ 1) = 1
        rw [map_one, map_one])
      (MonoidHom.ext fun e => congrArg ψ (hright e))))
    (fun _ => rfl) (fun _ => rfl)

/-- The local–global map of fundamental extensions is the identity on the character group of
`L ⧸ M`. -/
theorem fundamentalLocalGlobal_inl (ψ : D.Character) :
    D.fundamentalLocalGlobal R trivial skew j hj S φ Sv κ g hinl hright hκ
        (((D.comap φ).fundamentalExtension Sv).inl ψ) =
      (D.globalFundamentalExtension R trivial skew j hj S).inl ψ :=
  baerSumMap_inl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ

/-- The local–global map of fundamental extensions covers `a ↦ [φ a]`. -/
theorem fundamentalLocalGlobal_rightHom (z : (D.comap φ).Fundamental Sv) :
    (D.globalFundamentalExtension R trivial skew j hj S).rightHom
        (D.fundamentalLocalGlobal R trivial skew j hj S φ Sv κ g hinl hright hκ z) =
      QuotientGroup.mk' R (φ (((D.comap φ).fundamentalExtension Sv).rightHom z)) :=
  baerSumMap_rightHom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z

/-- The local–global map of fundamental extensions on the class of a pair. -/
theorem fundamentalLocalGlobal_mk (e : (D.comap φ).Extension) (a : Av) (χ : Dual.Character Ev)
    (he : (D.comap φ).projection e = a) (hχ : ∀ b, χ (Sv.inl b) = (D.comap φ).pairing b a) :
    D.fundamentalLocalGlobal R trivial skew j hj S φ Sv κ g hinl hright hκ
        ((D.comap φ).fundamentalMk Sv e a χ he hχ) =
      D.globalFundamentalMk R trivial skew j hj S (D.comapExtension φ e) (φ a) (χ.comp g)
        (congrArg φ he)
        (fun b => by
          change χ (g (S.inl b)) = D.pairing (j b) (φ a)
          rw [hinl, hχ]
          exact (hκ b a).symm) :=
  rfl

section LGroup

variable {G : Type y} [Group G] {W : Type*} [Group W] {Wv : Type*} [Group Wv]
  (ζ : D.Character →* Subgroup.center G) (ρ : W →* A ⧸ R) (ρv : Wv →* Av) (ι : Wv →* W)
  (hρ : ∀ w, ρ (ι w) = QuotientGroup.mk' R (φ (ρv w)))

/-- The map from the L-group extension of the pulled-back data over `W_v` to the global L-group
extension over `W`, for a homomorphism `ι : W_v → W` with `ρ(ι w) = [φ(ρ_v w)]`. -/
def lGroupLocalGlobal :
    PushoutPullback ((D.comap φ).fundamentalExtension Sv)
        ((D.comap φ).fundamentalExtension_central Sv) ζ ρv →*
      PushoutPullback (D.globalFundamentalExtension R trivial skew j hj S)
        (D.globalFundamentalExtension_central R trivial skew j hj S) ζ ρ :=
  pushoutPullbackMap ((D.comap φ).fundamentalExtension Sv)
    ((D.comap φ).fundamentalExtension_central Sv) ζ ρv
    (D.globalFundamentalExtension R trivial skew j hj S)
    (D.globalFundamentalExtension_central R trivial skew j hj S) ζ ρ
    (D.fundamentalLocalGlobal R trivial skew j hj S φ Sv κ g hinl hright hκ)
    (MonoidHom.id D.Character) ((QuotientGroup.mk' R).comp φ) ι
    (D.fundamentalLocalGlobal_inl R trivial skew j hj S φ Sv κ g hinl hright hκ)
    (D.fundamentalLocalGlobal_rightHom R trivial skew j hj S φ Sv κ g hinl hright hκ)
    (fun _ => rfl) hρ

/-- The local–global map of L-group extensions is the identity on `G`. -/
theorem lGroupLocalGlobal_inl (c : G) :
    D.lGroupLocalGlobal R trivial skew j hj S φ Sv κ g hinl hright hκ ζ ρ ρv ι hρ
        (((D.comap φ).lGroupExtension Sv ζ ρv).inl c) =
      (D.globalLGroupExtension R trivial skew j hj S ζ ρ).inl c :=
  pushoutPullbackMap_inl _ _ ζ ρv _ _ ζ ρ _ _ _ ι _ _ _ hρ c

/-- The local–global map of L-group extensions covers `ι : W_v → W`. -/
@[simp] theorem lGroupLocalGlobal_rightHom
    (z : PushoutPullback ((D.comap φ).fundamentalExtension Sv)
      ((D.comap φ).fundamentalExtension_central Sv) ζ ρv) :
    (D.globalLGroupExtension R trivial skew j hj S ζ ρ).rightHom
        (D.lGroupLocalGlobal R trivial skew j hj S φ Sv κ g hinl hright hκ ζ ρ ρv ι hρ z) =
      ι (((D.comap φ).lGroupExtension Sv ζ ρv).rightHom z) :=
  rfl

/-- The local–global map of L-group extensions carries the canonical splitting over the kernel
of `ρ_v` to the canonical splitting over the kernel of `ρ`. -/
theorem lGroupLocalGlobal_kerSplitting (w : ρv.ker) :
    D.lGroupLocalGlobal R trivial skew j hj S φ Sv κ g hinl hright hκ ζ ρ ρv ι hρ
        ((D.comap φ).lGroupKerSplitting Sv ζ ρv w) =
      D.globalLGroupKerSplitting R trivial skew j hj S ζ ρ
        ⟨ι w, pullbackMap_mem_ker ρv ρ ι ((QuotientGroup.mk' R).comp φ) hρ w⟩ :=
  pushoutPullbackMap_kerSplitting _ _ ζ ρv _ _ ζ ρ _ _ _ ι _ _ _ hρ w

end LGroup

end LocalGlobal

end Global

end FirstTwistData

end Langlands.Covering.Dual
