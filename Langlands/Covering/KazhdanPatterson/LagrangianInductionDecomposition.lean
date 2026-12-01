import Langlands.Covering.KazhdanPatterson.ExtensionCoinductionDecomposition
import Langlands.Covering.KazhdanPatterson.LagrangianInduction
import Langlands.Representation.Clifford.Coinduction
import Langlands.VirtualRepresentation.ExactInductionTransitivity

/-! # Induction from `H` as a sum of Lagrangian inductions

Kaplan–Lapid–Zou, proof of Proposition 3.10 (2): for a special pair `(H, N)`, a Lagrangian
subgroup `L` of `N` and a character `θ` of `L`, the coinduction of a representation `τ` of `H`
that is locally-`θ` on `L ∩ H` is isomorphic to the direct sum of the Lagrangian inductions
`Ind_{LH}^G τ[θ']`, `θ'` running over the characters of `L` that agree with `θ` on `L ∩ H`.

The inverse isomorphism is, on each summand, the inclusion of function spaces.

Two general facts on coinduction are proved on the way: coinduction from a subgroup of finite
index commutes with direct sums, and coinduction along the inclusion `T ≤ S` is coinduction
along the subtype of `T.subgroupOf S`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

open scoped DirectSum

universe uG uV uI

section CoinductionDirectSum

variable {G : Type uG} [Group G] (K : Subgroup G) {ι : Type uI} [DecidableEq ι]
  {W : ι → Type uV} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  (σ : ∀ i, Representation ℂ K (W i))

/-- The coinduction of the inclusion of the `i`-th summand: `f ↦ (g ↦ ι_i (f g))`. -/
def coindLof (i : ι) :
    Representation.coindV K.subtype (σ i) →ₗ[ℂ]
      Representation.coindV K.subtype (Representation.directSum σ) where
  toFun f := ⟨fun g => DirectSum.lof ℂ ι W i (f.1 g), fun k g => by
    change DirectSum.lof ℂ ι W i (f.1 (K.subtype k * g)) =
      DirectSum.lmap (fun j => σ j k) (DirectSum.lof ℂ ι W i (f.1 g))
    rw [DirectSum.lmap_lof, f.2 k g]⟩
  map_add' f f' := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun _ => map_smul _ _ _)

/-- The intertwining map from the direct sum of the coinductions of the `σ i` to the coinduction
of their direct sum. -/
def coindDirectSumMap :
    (Representation.directSum fun i => (σ i).coind K.subtype).IntertwiningMap
      ((Representation.directSum σ).coind K.subtype) where
  toLinearMap := DirectSum.toModule ℂ ι _ (coindLof K σ)
  isIntertwining' g := by
    refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, Representation.directSum_apply, DirectSum.lmap_lof,
      DirectSum.toModule_lof]
    rfl

/-- On the `i`-th summand the map is the coinduced inclusion `coindLof`. -/
theorem coindDirectSumMap_lof (i : ι) (f : Representation.coindV K.subtype (σ i)) :
    coindDirectSumMap K σ
        (DirectSum.lof ℂ ι (fun i => Representation.coindV K.subtype (σ i)) i f) =
      coindLof K σ i f := by
  change DirectSum.toModule ℂ ι (Representation.coindV K.subtype (Representation.directSum σ))
    (coindLof K σ) (DirectSum.lof ℂ ι (fun i => Representation.coindV K.subtype (σ i)) i f) = _
  rw [DirectSum.toModule_lof]

/-- The `j`-th component of the value at `g` of the image of `F` is the value at `g` of the
`j`-th component of `F`. -/
theorem coindDirectSumMap_apply_apply
    (F : ⨁ i, Representation.coindV K.subtype (σ i)) (g : G) (j : ι) :
    ((coindDirectSumMap K σ F).1 g) j = (F j).1 g := by
  induction F using DirectSum.induction_on with
  | zero => simp
  | of i f =>
    rw [← DirectSum.lof_eq_of ℂ, coindDirectSumMap_lof]
    change (DirectSum.of W i (f.1 g)) j =
      ((DirectSum.of (fun i => Representation.coindV K.subtype (σ i)) i f) j).1 g
    by_cases hij : j = i
    · subst hij
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hij, DirectSum.of_eq_of_ne _ _ _ hij]
      rfl
  | add F F' hF hF' =>
    rw [map_add, Submodule.coe_add, Pi.add_apply, DirectSum.add_apply, hF, hF',
      DirectSum.add_apply, Submodule.coe_add, Pi.add_apply]

/-- The map is injective: by `coindDirectSumMap_apply_apply` the image of `F` determines the
values of all components of `F`. -/
theorem coindDirectSumMap_injective : Function.Injective (coindDirectSumMap K σ) := by
  intro F F' hFF'
  refine DirectSum.ext fun j => Subtype.ext (funext fun g => ?_)
  rw [← coindDirectSumMap_apply_apply, ← coindDirectSumMap_apply_apply, hFF']

/-- On the functions supported on `K`, the map is the extension by zero of the inclusion. -/
theorem coindDirectSumMap_lof_extendByZero (i : ι) (x : W i) :
    coindDirectSumMap K σ (DirectSum.lof ℂ ι (fun i => Representation.coindV K.subtype (σ i)) i
        (Clifford.extendByZero K (σ i) x)) =
      Clifford.extendByZero K (Representation.directSum σ) (DirectSum.lof ℂ ι W i x) := by
  rw [coindDirectSumMap_lof]
  refine Subtype.ext (funext fun y => ?_)
  change DirectSum.lof ℂ ι W i ((Clifford.extendByZero K (σ i) x).1 y) = _
  by_cases hy : y ∈ K
  · rw [Clifford.extendByZero_apply_of_mem _ hy, Clifford.extendByZero_apply_of_mem _ hy]
    change _ = DirectSum.lmap (fun j => σ j ⟨y, hy⟩) (DirectSum.lof ℂ ι W i x)
    rw [DirectSum.lmap_lof]
  · rw [Clifford.extendByZero_apply_of_not_mem _ hy, Clifford.extendByZero_apply_of_not_mem _ hy,
      map_zero]

/-- For `K` of finite index, every function in the coinduction of the direct sum is a finite
sum of translates of extensions by zero, so the map is surjective. -/
theorem coindDirectSumMap_surjective [K.FiniteIndex] :
    Function.Surjective (coindDirectSumMap K σ) := by
  set Φ := coindDirectSumMap K σ
  have hstable : ∀ (g : G) (f : Representation.coindV K.subtype (Representation.directSum σ)),
      f ∈ LinearMap.range Φ.toLinearMap →
        (Representation.directSum σ).coind K.subtype g f ∈ LinearMap.range Φ.toLinearMap := by
    rintro g _ ⟨F, rfl⟩
    exact ⟨Representation.directSum (fun i => (σ i).coind K.subtype) g F,
      LinearMap.congr_fun (Φ.isIntertwining' g) F⟩
  have hext : ∀ w : ⨁ i, W i,
      Clifford.extendByZero K (Representation.directSum σ) w ∈ LinearMap.range Φ.toLinearMap := by
    intro w
    induction w using DirectSum.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | of i x =>
      rw [← DirectSum.lof_eq_of ℂ]
      exact ⟨_, coindDirectSumMap_lof_extendByZero K σ i x⟩
    | add w w' hw hw' => rw [map_add]; exact add_mem hw hw'
  intro f
  rw [← Clifford.sum_coind_extendByZero f]
  exact Submodule.sum_mem _ fun q _ => hstable _ _ (hext _)

/-- Coinduction from a subgroup of finite index commutes with direct sums. -/
def coindDirectSumEquiv [K.FiniteIndex] :
    (Representation.directSum fun i => (σ i).coind K.subtype).Equiv
      ((Representation.directSum σ).coind K.subtype) :=
  (coindDirectSumMap K σ).ofBijective
    ⟨coindDirectSumMap_injective K σ, coindDirectSumMap_surjective K σ⟩

end CoinductionDirectSum

section Inclusion

variable {G : Type uG} [Group G] {S T : Subgroup G} (hTS : T ≤ S)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Coinduction along the inclusion `T → S` is coinduction along the subtype of
`T.subgroupOf S`, transported by `Subgroup.subgroupOfEquivOfLe`: both consist of the same
functions on `S`. -/
def coindInclusionEquiv (τ : Representation ℂ T V) :
    (τ.coind (Subgroup.inclusion hTS)).Equiv
      (Representation.coind (T.subgroupOf S).subtype
        (τ.comp (Subgroup.subgroupOfEquivOfLe hTS).toMonoidHom)) where
  toFun f := ⟨f.1, fun t x => f.2 (Subgroup.subgroupOfEquivOfLe hTS t) x⟩
  invFun f := ⟨f.1, fun t x => f.2 ⟨⟨t, hTS t.2⟩, t.2⟩ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' _ := rfl

end Inclusion

section Lagrangian

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

open scoped Classical in
/-- Kaplan–Lapid–Zou, proof of Proposition 3.10 (2): for a special pair `(H, N)`, a subgroup
`L ≤ N` that is Lagrangian in `N`, a character `θ` of `L` and a representation `τ` of `H` that is
locally-`θ` on `L ∩ H`, `Ind_H^G τ` is isomorphic to the direct sum of the Lagrangian inductions
`Ind_{LH}^G τ[θ']`, `θ'` running over the characters of `L` that agree with `θ` on `L ∩ H`. -/
def coindLagrangianInductionEquiv (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    (τ.coind H.subtype).Equiv
      (Representation.directSum fun θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ H → θ' z = θ z} =>
        lagrangianInduction h hLN hLag θ'.1 τ (hτ.congr θ'.2)) :=
  have : H.FiniteIndex := ⟨h.index_ne_zero⟩
  have := h.finiteIndex_sup L
  ((FiniteRep.coindTransEquiv (le_sup_right : H ≤ L ⊔ H) τ).symm.trans
    (Clifford.coindEquivOfEquiv _ ((coindInclusionEquiv le_sup_right τ).symm.trans
      (coindExtensionsEquiv L H (h.le_centralizer_of_le hLN)
        (le_centralizer_self_of_isLagrangian hLN hLag) h.index_ne_zero
        (fun z => h.pow_index_mem z) θ τ hτ)))).trans
    (coindDirectSumEquiv (L ⊔ H)
      (fun θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ H → θ' z = θ z} =>
        lagrangianExtension h hLN hLag θ'.1 τ (hτ.congr θ'.2))).symm

open scoped Classical in
/-- The inverse of `coindLagrangianInductionEquiv` is, on each summand, the inclusion of function
spaces: a function in the model of `Ind_{LH}^G τ[θ']` is sent to the same function on `G`. -/
theorem coindLagrangianInductionEquiv_symm_lof_apply (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ)
    (θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ H → θ' z = θ z})
    (f : Representation.coindV (L ⊔ H).subtype
      (lagrangianExtension h hLN hLag θ'.1 τ (hτ.congr θ'.2))) (g : G) :
    ((coindLagrangianInductionEquiv h hLN hLag θ τ hτ).symm
        (DirectSum.lof ℂ _
          (fun θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ H → θ' z = θ z} =>
            Representation.coindV (L ⊔ H).subtype
              (lagrangianExtension h hLN hLag θ'.1 τ (hτ.congr θ'.2))) θ' f)).1 g = f.1 g := by
  have : H.FiniteIndex := ⟨h.index_ne_zero⟩
  have := h.finiteIndex_sup L
  change (((coindInclusionEquiv le_sup_right τ)
    ((coindExtensionsEquiv L H (h.le_centralizer_of_le hLN)
        (le_centralizer_self_of_isLagrangian hLN hLag) h.index_ne_zero
        (fun z => h.pow_index_mem z) θ τ hτ).symm
      (((coindDirectSumMap (L ⊔ H)
        (fun θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ H → θ' z = θ z} =>
          lagrangianExtension h hLN hLag θ'.1 τ (hτ.congr θ'.2)))
        (DirectSum.lof ℂ _
          (fun θ' : {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ H → θ' z = θ z} =>
            Representation.coindV (L ⊔ H).subtype
              (lagrangianExtension h hLN hLag θ'.1 τ (hτ.congr θ'.2))) θ' f)).1 g))).1 1) = f.1 g
  rw [coindDirectSumMap_lof]
  change (((coindInclusionEquiv le_sup_right τ)
    ((coindExtensionsEquiv L H (h.le_centralizer_of_le hLN)
        (le_centralizer_self_of_isLagrangian hLN hLag) h.index_ne_zero
        (fun z => h.pow_index_mem z) θ τ hτ).symm
      (DirectSum.lof ℂ _ (fun _ => V) θ' (f.1 g)))).1 1) = f.1 g
  rw [coindExtensionsEquiv_symm_lof]
  exact extensionCoindMap_apply_one L H (h.le_centralizer_of_le hLN)
    (le_centralizer_self_of_isLagrangian hLN hLag) h.index_ne_zero
    (fun z => h.pow_index_mem z) τ θ'.1 (hτ.congr θ'.2) (f.1 g)

end Lagrangian

end Langlands.KazhdanPatterson
