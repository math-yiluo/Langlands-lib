import Langlands.Covering.Dual.GlobalFundamentalExtension

/-! # Local–global maps of fundamental extensions along a change of lattice

Let `D` be first-twist data on a commutative group `A` and a lattice `L`, with sublattice `M`,
form `Q` and pairing `h`, and let `D'` be first-twist data on `A'` and `L'`. A linear map
`e : L → L'` with `e(M) ⊆ M'` and `Q'(e y) = Q(y)`, together with a homomorphism `φ : A' → A`
with `h(φ a, φ b) = h'(a, b)`, induces

* the homomorphism `L ⧸ M → L' ⧸ M'` and, by precomposition, a homomorphism `ψ ↦ ψ ∘ ē` from the
  characters of `L' ⧸ M'` to the characters of `L ⧸ M`;
* the homomorphism `(χ, a) ↦ (χ ∘ ē, φ a)` of first twists.

For a subgroup `R` of `A` on which `h` is trivial, a homomorphism `j : K → A` into `R`, an abelian
extension `E` of `L ⧸ M` by `K` and an abelian extension `E_v` of `L' ⧸ M'` by `A'`, a
homomorphism `g : E → E_v` over `L ⧸ M → L' ⧸ M'` restricting to `κ : K → A'` with
`h(j b, φ a) = h'(κ b, a)` induces the map `(a, χ) ↦ ([φ a], χ ∘ g)` of second twists. Together
they give a homomorphism from the fundamental extension of `D'` and `E_v` to the global
fundamental extension of `D`, `R`, `j` and `E`: on the kernels it is the character map, and it
covers `a ↦ [φ a]`. Pushing out along homomorphisms `ζ'`, `ζ` from the character groups to the
centres of groups `G'`, `G`, compatible with a homomorphism `γ : G' → G`, and pulling back along
`ρ_v : W_v → A'` and `ρ : W → A ⧸ R` with `ρ ∘ ι = [φ ∘ ρ_v]` for a homomorphism
`ι : W_v → W`, gives a homomorphism of L-group extensions that is `γ` on the kernels and covers
`ι`.

`fundamentalLocalGlobal` of `Langlands.Covering.Dual.GlobalFundamentalExtension` treats the case
in which the lattice data are the same and `D'` is the pull-back of `D` along `φ`. -/

universe u v w x

open Langlands.GroupTheory

set_option autoImplicit false

namespace Langlands.Covering.Dual

section PushoutPullbackMapOfHom

variable {Z E A G W Z' E' A' G' W' : Type*} [Group Z] [Group E] [Group A] [Group G] [Group W]
  [Group Z'] [Group E'] [Group A'] [Group G'] [Group W']
variable (S : GroupExtension Z E A) (hS : S.inl.range ≤ Subgroup.center E)
  (ζ : Z →* Subgroup.center G) (ρ : W →* A)
  (S' : GroupExtension Z' E' A') (hS' : S'.inl.range ≤ Subgroup.center E')
  (ζ' : Z' →* Subgroup.center G') (ρ' : W' →* A')
  (f : E →* E') (α : Z →* Z') (γ : G →* G') (β : A →* A') (ι : W →* W')
  (hinl : ∀ z, f (S.inl z) = S'.inl (α z)) (hright : ∀ e, S'.rightHom (f e) = β (S.rightHom e))
  (hγ : ∀ z, γ (ζ z : G) = (ζ' (α z) : G')) (hρ : ∀ w, ρ' (ι w) = β (ρ w))

/-- The map of pushout–pullback extensions induced by a homomorphism `f` of central extensions
over `β : A → A'` restricting to `α : Z → Z'`, a homomorphism `γ : G → G'` of the new kernels
with `γ ∘ ζ = ζ' ∘ α`, and a homomorphism `ι : W → W'` with `ρ' ∘ ι = β ∘ ρ`. -/
def pushoutPullbackMapOfHom : PushoutPullback S hS ζ ρ →* PushoutPullback S' hS' ζ' ρ' :=
  pullbackMap (centralPushoutExtension S hS ζ).rightHom ρ
    (centralPushoutExtension S' hS' ζ').rightHom ρ'
    (centralPushoutMap S hS ζ S' hS' ζ' f α γ hinl hγ) ι β
    (centralPushoutMap_rightHom S hS ζ S' hS' ζ' f α γ hinl hγ β hright) hρ

/-- The map of pushout–pullback extensions is `γ` on the kernels. -/
theorem pushoutPullbackMapOfHom_inl (g : G) :
    pushoutPullbackMapOfHom S hS ζ ρ S' hS' ζ' ρ' f α γ β ι hinl hright hγ hρ
        ((pushoutPullbackExtension S hS ζ ρ).inl g) =
      (pushoutPullbackExtension S' hS' ζ' ρ').inl (γ g) :=
  pullbackMap_inl ρ ρ' _ ι β hρ _ _ γ _ (centralPushoutMap_inl S hS ζ S' hS' ζ' f α γ hinl hγ) g

/-- The map of pushout–pullback extensions covers `ι`. -/
@[simp] theorem pushoutPullbackMapOfHom_rightHom (x : PushoutPullback S hS ζ ρ) :
    (pushoutPullbackExtension S' hS' ζ' ρ').rightHom
        (pushoutPullbackMapOfHom S hS ζ ρ S' hS' ζ' ρ' f α γ β ι hinl hright hγ hρ x) =
      ι ((pushoutPullbackExtension S hS ζ ρ).rightHom x) :=
  rfl

/-- The map of pushout–pullback extensions carries the canonical splitting over the kernel of
`ρ` to the canonical splitting over the kernel of `ρ'`. -/
theorem pushoutPullbackMapOfHom_kerSplitting (w : ρ.ker) :
    pushoutPullbackMapOfHom S hS ζ ρ S' hS' ζ' ρ' f α γ β ι hinl hright hγ hρ
        (pushoutPullbackKerSplitting S hS ζ ρ w) =
      pushoutPullbackKerSplitting S' hS' ζ' ρ' ⟨ι w, pullbackMap_mem_ker ρ ρ' ι β hρ w⟩ :=
  pullbackMap_kerLift _ ρ _ ρ' _ ι β _ hρ w

end PushoutPullbackMapOfHom

namespace FirstTwistData

attribute [local instance] trivialAction

variable {A : Type u} [CommGroup A] {L : Type v} [AddCommGroup L] [Module ℤ L]
  (D : FirstTwistData A L)
  {A' : Type w} [CommGroup A'] {L' : Type x} [AddCommGroup L'] [Module ℤ L']
  (D' : FirstTwistData A' L')

section LatticeChange

variable (e : L →ₗ[ℤ] L') (hM : D.M ≤ D'.M.comap e)

/-- The homomorphism `L ⧸ M → L' ⧸ M'` induced by `e`, as a homomorphism of multiplicative
groups. -/
def latticeQuotientMap : Multiplicative (L ⧸ D.M) →* Multiplicative (L' ⧸ D'.M) :=
  AddMonoidHom.toMultiplicative (D.M.mapQ D'.M e hM).toAddMonoidHom

@[simp] theorem latticeQuotientMap_mk (y : L) :
    D.latticeQuotientMap D' e hM (Multiplicative.ofAdd (Submodule.Quotient.mk y)) =
      Multiplicative.ofAdd (Submodule.Quotient.mk (e y)) :=
  rfl

/-- Characters of `L' ⧸ M'` restricted along `L ⧸ M → L' ⧸ M'`. -/
def characterMap : D'.Character →* D.Character :=
  precompose (D.latticeQuotientMap D' e hM)

@[simp] theorem characterMap_apply (ψ : D'.Character) :
    D.characterMap D' e hM ψ = ψ.comp (D.latticeQuotientMap D' e hM) :=
  rfl

variable (φ : A' →* A) (hQ : ∀ y, D'.Q (e y) = D.Q y)
  (hφ : ∀ a b, D.pairing (φ a) (φ b) = D'.pairing a b)

include hQ hφ in
/-- The character map carries the first-twist cocycle of `D'` at `(a, b)` to the first-twist
cocycle of `D` at `(φ a, φ b)`. -/
theorem characterMap_c₁ (a b : A') :
    D.characterMap D' e hM (D'.c₁ a b) = D.c₁ (φ a) (φ b) := by
  refine MonoidHom.ext fun z => ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective D.M (Multiplicative.toAdd z)
  have hz : z = Multiplicative.ofAdd (Submodule.Quotient.mk y) := by
    rw [hy]
    rfl
  subst hz
  rw [characterMap_apply, MonoidHom.comp_apply, latticeQuotientMap_mk, c₁_apply_mk, c₁_apply_mk,
    hQ, hφ]

/-- The homomorphism `(χ, a) ↦ (χ ∘ ē, φ a)` from the first twist of `D'` to the first twist of
`D`. -/
def extensionMap : D'.Extension →* D.Extension where
  toFun x := ⟨D.characterMap D' e hM x.left, φ x.right⟩
  map_one' := NormalizedTwoCocycle.Extension.ext (map_one _) (map_one φ)
  map_mul' x y := NormalizedTwoCocycle.Extension.ext (by
      change D.characterMap D' e hM (x.left * y.left * D'.c₁ x.right y.right) =
        D.characterMap D' e hM x.left * D.characterMap D' e hM y.left *
          D.c₁ (φ x.right) (φ y.right)
      rw [map_mul, map_mul, D.characterMap_c₁ D' e hM φ hQ hφ])
    (map_mul φ x.right y.right)

@[simp] theorem extensionMap_left (x : D'.Extension) :
    (D.extensionMap D' e hM φ hQ hφ x).left = D.characterMap D' e hM x.left :=
  rfl

@[simp] theorem extensionMap_right (x : D'.Extension) :
    (D.extensionMap D' e hM φ hQ hφ x).right = φ x.right :=
  rfl

theorem extensionMap_inclusion (ψ : D'.Character) :
    D.extensionMap D' e hM φ hQ hφ (D'.inclusion ψ) = D.inclusion (D.characterMap D' e hM ψ) :=
  NormalizedTwoCocycle.Extension.ext rfl (map_one φ)

@[simp] theorem projection_extensionMap (x : D'.Extension) :
    D.projection (D.extensionMap D' e hM φ hQ hφ x) = φ (D'.projection x) :=
  rfl

@[simp] theorem extensionMap_sectionMap (a : A') :
    D.extensionMap D' e hM φ hQ hφ (D'.sectionMap a) = D.sectionMap (φ a) :=
  NormalizedTwoCocycle.Extension.ext (map_one _) rfl

section Global

variable (R : Subgroup A) (trivial : ∀ r s : R, D.pairing (r : A) (s : A) = 1)
  (skew : ∀ a b : A, D.pairing b a = (D.pairing a b)⁻¹)
  {K : Type*} [CommGroup K] (j : K →* A) (hj : ∀ b, j b ∈ R)
  {E : Type*} [CommGroup E] (S : GroupExtension K E (Multiplicative (L ⧸ D.M)))
  {Ev : Type*} [CommGroup Ev] (Sv : GroupExtension A' Ev (Multiplicative (L' ⧸ D'.M)))
  (κ : K →* A') (g : E →* Ev)
  (hinl : ∀ b, g (S.inl b) = Sv.inl (κ b))
  (hright : ∀ x, Sv.rightHom (g x) = D.latticeQuotientMap D' e hM (S.rightHom x))
  (hκ : ∀ b a, D.pairing (j b) (φ a) = D'.pairing (κ b) a)

/-- The map `(a, χ) ↦ ([φ a], χ ∘ g)` from the second twist of `D'` formed with `E_v` to the
global second twist of `D` formed with `E`. -/
def secondTwistLatticeChange :
    characterPullback Sv.inl (pairingCharacter D'.pairing) →*
      characterPullback S.inl (pairingCharacter (D.quotientPairing R trivial j hj)) :=
  ((((QuotientGroup.mk' R).comp φ).prodMap (precompose g)).comp
      (characterPullback Sv.inl (pairingCharacter D'.pairing)).subtype).codRestrict
    (characterPullback S.inl (pairingCharacter (D.quotientPairing R trivial j hj))) (by
      rintro ⟨⟨a, χ⟩, hx⟩
      have hχ := (mem_characterPullback_pairing Sv.inl D'.pairing a χ).mp hx
      apply (mem_characterPullback_pairing S.inl (D.quotientPairing R trivial j hj) _ _).mpr
      intro b
      change χ (g (S.inl b)) = D.pairing (j b) (φ a)
      rw [hinl, hχ]
      exact (hκ b a).symm)

@[simp] theorem secondTwistLatticeChange_val
    (x : characterPullback Sv.inl (pairingCharacter D'.pairing)) :
    (D.secondTwistLatticeChange D' φ R trivial j hj S Sv κ g hinl hκ x).val =
      (QuotientGroup.mk' R (φ x.val.1), x.val.2.comp g) :=
  rfl

/-- The homomorphism from the fundamental extension of `D'` formed with `E_v` to the global
fundamental extension of `D`: the class of `(x, (a, χ))` goes to the class of
`([(χ_x ∘ ē, φ a_x)], ([φ a], χ ∘ g))`. -/
def fundamentalLatticeChange :
    D'.Fundamental Sv →* D.GlobalFundamental R trivial skew j hj S :=
  baerSumMap D'.firstTwist (D'.secondTwist Sv) D'.firstTwist_central (D'.secondTwist_central Sv)
    (D.quotientFirstTwist R trivial skew) (D.globalSecondTwist R trivial j hj S)
    (D.quotientFirstTwist_central R trivial skew) (D.globalSecondTwist_central R trivial j hj S)
    ((D.quotientMap R trivial skew).comp (D.extensionMap D' e hM φ hQ hφ))
    (D.secondTwistLatticeChange D' φ R trivial j hj S Sv κ g hinl hκ)
    (D.characterMap D' e hM) ((QuotientGroup.mk' R).comp φ)
    (fun ψ => congrArg (D.quotientMap R trivial skew) (D.extensionMap_inclusion D' e hM φ hQ hφ ψ))
    (fun ψ => Subtype.ext (Prod.ext
      (by
        change QuotientGroup.mk' R (φ 1) = 1
        rw [map_one, map_one])
      (MonoidHom.ext fun x => congrArg ψ (hright x))))
    (fun _ => rfl) (fun _ => rfl)

/-- On the kernels the homomorphism of fundamental extensions is the character map. -/
theorem fundamentalLatticeChange_inl (ψ : D'.Character) :
    D.fundamentalLatticeChange D' e hM φ hQ hφ R trivial skew j hj S Sv κ g hinl hright hκ
        ((D'.fundamentalExtension Sv).inl ψ) =
      (D.globalFundamentalExtension R trivial skew j hj S).inl (D.characterMap D' e hM ψ) :=
  baerSumMap_inl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ

/-- The homomorphism of fundamental extensions covers `a ↦ [φ a]`. -/
theorem fundamentalLatticeChange_rightHom (z : D'.Fundamental Sv) :
    (D.globalFundamentalExtension R trivial skew j hj S).rightHom
        (D.fundamentalLatticeChange D' e hM φ hQ hφ R trivial skew j hj S Sv κ g hinl hright hκ
          z) =
      QuotientGroup.mk' R (φ ((D'.fundamentalExtension Sv).rightHom z)) :=
  baerSumMap_rightHom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z

/-- The homomorphism of fundamental extensions on the class of a pair. -/
theorem fundamentalLatticeChange_mk (x : D'.Extension) (a : A') (χ : Dual.Character Ev)
    (hx : D'.projection x = a) (hχ : ∀ b, χ (Sv.inl b) = D'.pairing b a) :
    D.fundamentalLatticeChange D' e hM φ hQ hφ R trivial skew j hj S Sv κ g hinl hright hκ
        (D'.fundamentalMk Sv x a χ hx hχ) =
      D.globalFundamentalMk R trivial skew j hj S (D.extensionMap D' e hM φ hQ hφ x) (φ a)
        (χ.comp g) (congrArg φ hx)
        (fun b => by
          change χ (g (S.inl b)) = D.pairing (j b) (φ a)
          rw [hinl, hχ]
          exact (hκ b a).symm) :=
  rfl

section LGroup

variable {G : Type*} [Group G] {G' : Type*} [Group G'] {W : Type*} [Group W]
  {Wv : Type*} [Group Wv]
  (ζ : D.Character →* Subgroup.center G) (ζ' : D'.Character →* Subgroup.center G')
  (γ : G' →* G) (hγ : ∀ ψ, γ (ζ' ψ : G') = (ζ (D.characterMap D' e hM ψ) : G))
  (ρ : W →* A ⧸ R) (ρv : Wv →* A') (ι : Wv →* W)
  (hρ : ∀ w, ρ (ι w) = QuotientGroup.mk' R (φ (ρv w)))

/-- The homomorphism from the L-group extension of `D'` and `E_v` over `W_v`, with kernel `G'`,
to the global L-group extension of `D` over `W`, with kernel `G`, induced by `γ : G' → G` and
`ι : W_v → W`. -/
def lGroupLatticeChange :
    PushoutPullback (D'.fundamentalExtension Sv) (D'.fundamentalExtension_central Sv) ζ' ρv →*
      PushoutPullback (D.globalFundamentalExtension R trivial skew j hj S)
        (D.globalFundamentalExtension_central R trivial skew j hj S) ζ ρ :=
  pushoutPullbackMapOfHom (D'.fundamentalExtension Sv) (D'.fundamentalExtension_central Sv) ζ' ρv
    (D.globalFundamentalExtension R trivial skew j hj S)
    (D.globalFundamentalExtension_central R trivial skew j hj S) ζ ρ
    (D.fundamentalLatticeChange D' e hM φ hQ hφ R trivial skew j hj S Sv κ g hinl hright hκ)
    (D.characterMap D' e hM) γ ((QuotientGroup.mk' R).comp φ) ι
    (D.fundamentalLatticeChange_inl D' e hM φ hQ hφ R trivial skew j hj S Sv κ g hinl hright hκ)
    (D.fundamentalLatticeChange_rightHom D' e hM φ hQ hφ R trivial skew j hj S Sv κ g hinl hright
      hκ) hγ hρ

/-- On the kernels the homomorphism of L-group extensions is `γ`. -/
theorem lGroupLatticeChange_inl (c : G') :
    D.lGroupLatticeChange D' e hM φ hQ hφ R trivial skew j hj S Sv κ g hinl hright hκ ζ ζ' γ hγ ρ
        ρv ι hρ ((D'.lGroupExtension Sv ζ' ρv).inl c) =
      (D.globalLGroupExtension R trivial skew j hj S ζ ρ).inl (γ c) :=
  pushoutPullbackMapOfHom_inl _ _ ζ' ρv _ _ ζ ρ _ _ γ _ ι _ _ hγ hρ c

/-- The homomorphism of L-group extensions covers `ι : W_v → W`. -/
@[simp] theorem lGroupLatticeChange_rightHom
    (z : PushoutPullback (D'.fundamentalExtension Sv) (D'.fundamentalExtension_central Sv) ζ'
      ρv) :
    (D.globalLGroupExtension R trivial skew j hj S ζ ρ).rightHom
        (D.lGroupLatticeChange D' e hM φ hQ hφ R trivial skew j hj S Sv κ g hinl hright hκ ζ ζ' γ
          hγ ρ ρv ι hρ z) =
      ι ((D'.lGroupExtension Sv ζ' ρv).rightHom z) :=
  rfl

/-- The homomorphism of L-group extensions carries the canonical splitting over the kernel of
`ρ_v` to the canonical splitting over the kernel of `ρ`. -/
theorem lGroupLatticeChange_kerSplitting (w : ρv.ker) :
    D.lGroupLatticeChange D' e hM φ hQ hφ R trivial skew j hj S Sv κ g hinl hright hκ ζ ζ' γ hγ ρ
        ρv ι hρ (D'.lGroupKerSplitting Sv ζ' ρv w) =
      D.globalLGroupKerSplitting R trivial skew j hj S ζ ρ
        ⟨ι w, pullbackMap_mem_ker ρv ρ ι ((QuotientGroup.mk' R).comp φ) hρ w⟩ :=
  pushoutPullbackMapOfHom_kerSplitting _ _ ζ' ρv _ _ ζ ρ _ _ γ _ ι _ _ hγ hρ w

end LGroup

end Global

end LatticeChange

end FirstTwistData

end Langlands.Covering.Dual
