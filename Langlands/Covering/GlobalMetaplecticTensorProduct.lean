import Langlands.Covering.GenuineBlockCovers
import Langlands.Covering.GenuineCuspForms

/-!
# The global metaplectic tensor product on a cover of a block Levi subgroup

Let `p : E →* GL_r(𝔸_K)` be a homomorphism from a topological group, `B` an ordered block shape
`r = r₁ + ⋯ + r_k`, `M̃ = coveredLevi p B` the preimage of the Levi subgroup, `s` a lift of the
rational points and `n` a natural number. For each block `i` let `V i` be a space of functions on
the block cover `GL̃_{r_i}(𝔸) = coveredBlock p B i`. Following Takeda, this module defines:

* `σ_i`, the restrictions of the functions in `V i` to `H_i = GL_{r_i}(K) GL̃^{(n)}_{r_i}(𝔸)`;
* the span of the products `(h_i)_i ↦ ∏ φ_i(h_i)` with `φ_i ∈ σ_i`, as functions on `∏ H_i`;
* `σ = σ₁ ⊗̃ ⋯ ⊗̃ σ_k`, the functions on `H = M(K) M̃^{(n)}(𝔸)` whose pullback along the ordered
  product `∏ H_i → H` lies in that span;
* for a subgroup `H` of `M̃` and a space `S` of functions on `H`, the continuous functions on `M̃`
  of finite level and with smooth archimedean slices relative to the restriction of `p` to `M̃`,
  all of whose translates restrict to `H` inside `S`. When `S` is stable under right translation by
  `H`, evaluation at the identity `f ↦ (m ↦ f(m)(1))` identifies these functions with the maps
  `f : M̃ → S` satisfying `f(h m) = h · f(m)` whose evaluations at the identity satisfy the same
  regularity conditions. This is a scalar realization: the conditions concern `m ↦ f(m)(1)` only,
  and for an arbitrary `H` they do not make `f` continuous for a topology on `S`. For `S = σ` and
  Takeda's adelic covers it is the realization of Takeda's `Π(π₁, …, π_k)` by the functions
  `m ↦ f(m)(1)` of his (3.13); the module page compares it with smooth induction, using that
  Takeda's `H` contains the identity component of the archimedean part of `M̃` when `n > 0`;
* the functions on `M̃` on which the centre of `E` acts on the left by a character `ω`, as the
  character-equivariant functions `Whittaker.equivariantFunctions` for the centre of `E` lying
  in `M̃`;
* the functions on `M̃` all of whose translates restrict to cuspidal functions on every block cover;
* the predicate that a space `W` of functions on `M̃` is a metaplectic tensor product of the
  `V i` with respect to `ω`.
-/

noncomputable section

universe u v w

open Langlands.Global
open Langlands.GeneralLinear (BlockShape)

namespace Langlands.Covering.GenuineAutomorphic

section Invariant

variable {G : Type*} [Group G]

/-- A space of functions on `G` stable under right translation by `G`. -/
def IsRightTranslationInvariant (V : Submodule ℂ (G → ℂ)) : Prop :=
  ∀ g : G, ∀ φ ∈ V, Whittaker.rightTranslation ℂ G g φ ∈ V

/-- An irreducible space of functions under right translation: a nonzero space stable under right
translation by `G` whose only stable subspaces are `0` and itself. No topology is involved. -/
def IsIrreducibleRightTranslationInvariant (V : Submodule ℂ (G → ℂ)) : Prop :=
  V ≠ ⊥ ∧ IsRightTranslationInvariant V ∧
    ∀ W : Submodule ℂ (G → ℂ), W ≤ V → IsRightTranslationInvariant W → W = ⊥ ∨ W = V

end Invariant

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E]
  (p : E →* AdelicGL K r) (B : BlockShape r) (n : ℕ)
  (s : RationalGL K r →* E) (hs : p.comp s = AdelicGL.rational K r)

section Tensor

/-- Takeda's `σ_i = π_i ‖ H_i`: the restrictions to `H_i = GL_{r_i}(K) GL̃^{(n)}_{r_i}(𝔸)` of the
functions in a space `V` of functions on `GL̃_{r_i}(𝔸)`. -/
def blockRestriction (i : Fin B.length) (V : Submodule ℂ (coveredBlock p B i → ℂ)) :
    Submodule ℂ (coveredBlockRationalPowerSubgroup p B n s hs i → ℂ) :=
  V.map (LinearMap.funLeft ℂ ℂ Subtype.val)

/-- The functions `(h_i)_i ↦ ∏_i φ_i(h_i)` on `∏_i H_i` with `φ_i ∈ σ_i`, and their span: the
space `V_{σ₁} ⊗ ⋯ ⊗ V_{σ_k}` realized as functions on the direct product. -/
def blockRestrictionTensor (V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)) :
    Submodule ℂ ((∀ i, coveredBlockRationalPowerSubgroup p B n s hs i) → ℂ) :=
  Submodule.span ℂ
    {F | ∃ φ : ∀ i, coveredBlockRationalPowerSubgroup p B n s hs i → ℂ,
      (∀ i, φ i ∈ blockRestriction p B n s hs i (V i)) ∧ F = fun h => ∏ i, φ i (h i)}

/-- Takeda's `σ = σ₁ ⊗̃ ⋯ ⊗̃ σ_k`: the functions on `H = M(K) M̃^{(n)}(𝔸)` whose pullback along the
ordered product `(h_i)_i ↦ h₁ ⋯ h_k` lies in `V_{σ₁} ⊗ ⋯ ⊗ V_{σ_k}`. -/
def metaplecticTensorRestriction (V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)) :
    Submodule ℂ (coveredLeviRationalPowerSubgroup p B n s hs → ℂ) :=
  (blockRestrictionTensor p B n s hs V).comap
    (LinearMap.funLeft ℂ ℂ (coveredBlockProduct p B n s hs))

omit [TopologicalSpace E] in
theorem mem_metaplecticTensorRestriction
    (V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ))
    (F : coveredLeviRationalPowerSubgroup p B n s hs → ℂ) :
    F ∈ metaplecticTensorRestriction p B n s hs V ↔
      F ∘ coveredBlockProduct p B n s hs ∈ blockRestrictionTensor p B n s hs V :=
  Iff.rfl

end Tensor

section Induced

variable {p B}

/-- Functions on `M̃` induced from a space `S` of functions on a subgroup `H` of `M̃`: the
continuous functions `Φ`, of finite level and with smooth archimedean slices relative to the
restriction of `p` to `M̃`, such that for every `m` the function `h ↦ Φ(h m)` on `H` lies in `S`.

When `S` is stable under right translation by `H`, so that it is a representation of `H`,
evaluation at the identity `f ↦ (m ↦ f(m)(1))` identifies this space with the maps `f : M̃ → S`
satisfying `f(h m) = h · f(m)` whose evaluations at the identity satisfy the same regularity
conditions. These conditions concern the scalar function `m ↦ f(m)(1)` only. For an arbitrary
`H` they do not make `f` continuous for a topology on `S`, even when `p` is the identity. The
space realizes the smooth induced representation `Ind_H^{M̃} S` when `E` is a topological group,
`p` is continuous and open with discrete kernel, `H` contains the identity component `C` of the
part of `M̃` lying over the archimedean Levi (as Takeda's `H` does for `n > 0`), and `S` carries
a topology with continuous evaluation at the identity in which the orbit maps of `C` are smooth;
the module page gives the argument and examples showing that the conditions on `p` and `H` are
needed. For a general `S` the condition is still defined, but it has no interpretation as an
induced representation. -/
def leviInducedFunctions (H : Subgroup (coveredLevi p B)) (S : Submodule ℂ (H → ℂ)) :
    Submodule ℂ (coveredLevi p B → ℂ) where
  carrier := {Φ | Continuous Φ ∧ HasFiniteLevel (coveredLeviProjection p B) Φ ∧
    IsArchimedeanSmooth (coveredLeviProjection p B) Φ ∧
      ∀ m : coveredLevi p B, (fun h : H => Φ ((h : coveredLevi p B) * m)) ∈ S}
  add_mem' := fun {_ _} H₁ H₂ =>
    ⟨H₁.1.add H₂.1, H₁.2.1.add H₂.2.1, H₁.2.2.1.add H₂.2.2.1,
      fun m => S.add_mem (H₁.2.2.2 m) (H₂.2.2.2 m)⟩
  zero_mem' := ⟨continuous_const, hasFiniteLevel_zero, isArchimedeanSmooth_zero,
    fun _ => S.zero_mem⟩
  smul_mem' := fun c {_} H =>
    ⟨H.1.const_smul c, H.2.1.smul c, H.2.2.1.smul c, fun m => S.smul_mem c (H.2.2.2 m)⟩

theorem mem_leviInducedFunctions (H : Subgroup (coveredLevi p B)) (S : Submodule ℂ (H → ℂ))
    (Φ : coveredLevi p B → ℂ) :
    Φ ∈ leviInducedFunctions H S ↔
      Continuous Φ ∧ HasFiniteLevel (coveredLeviProjection p B) Φ ∧
        IsArchimedeanSmooth (coveredLeviProjection p B) Φ ∧
          ∀ m : coveredLevi p B, (fun h : H => Φ ((h : coveredLevi p B) * m)) ∈ S :=
  Iff.rfl

variable (p B) in
/-- The central elements of `E` lying in `M̃`, as a subgroup `Z ∩ M̃` of `M̃`. -/
def coveredLeviCenter : Subgroup (coveredLevi p B) :=
  (Subgroup.center E).comap (coveredLevi p B).subtype

/-- The restriction of a character `ω` of the centre `Z` of `E` to `Z ∩ M̃`. -/
def coveredLeviCenterCharacter (ω : Subgroup.center E →* ℂˣ) : coveredLeviCenter p B →* ℂˣ :=
  ω.comp (((coveredLevi p B).subtype.comp (coveredLeviCenter p B).subtype).codRestrict
    (Subgroup.center E) fun z => z.2)

/-- The functions on `M̃` on which every central element `z` of `E` lying in `M̃` acts on the left
by the scalar `ω z`: the functions `Whittaker.equivariantFunctions` transforming on the left by
the restriction of `ω` to `Z ∩ M̃`. -/
def leviCentralCharacterFunctions (ω : Subgroup.center E →* ℂˣ) :
    Submodule ℂ (coveredLevi p B → ℂ) :=
  (Whittaker.equivariantFunctions (coveredLeviCenter p B)
    (coveredLeviCenterCharacter ω)).toSubmodule

omit [TopologicalSpace E] in
theorem mem_leviCentralCharacterFunctions (ω : Subgroup.center E →* ℂˣ)
    (Φ : coveredLevi p B → ℂ) :
    Φ ∈ leviCentralCharacterFunctions ω ↔
      ∀ (z : Subgroup.center E) (hz : (z : E) ∈ coveredLevi p B) (m : coveredLevi p B),
        Φ (⟨z, hz⟩ * m) = (ω z : ℂ) * Φ m :=
  ⟨fun h z hz m => h ⟨⟨z, hz⟩, z.2⟩ m, fun h z m => h ⟨_, z.2⟩ (z : coveredLevi p B).2 m⟩

end Induced

section Product

/-- The functions `leviInducedFunctions H σ` induced from `σ = σ₁ ⊗̃ ⋯ ⊗̃ σ_k` for
`H = M(K) M̃^{(n)}(𝔸)`. For Takeda's adelic covers it is the realization of his
`Π(π₁, …, π_k) = Ind_H^{M̃} σ` by the functions of (3.13): the evaluations `m ↦ f(m)(1)` of the
maps `f : M̃ → σ` with `f(h m) = h · f(m)` whose evaluations are smooth on `M̃`. It is the image of
the smooth induced representation when `σ` carries a topology as in the comparison on the module
page. -/
def metaplecticInducedFunctions (V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)) :
    Submodule ℂ (coveredLevi p B → ℂ) :=
  leviInducedFunctions (coveredLeviRationalPowerSubgroup p B n s hs)
    (metaplecticTensorRestriction p B n s hs V)

/-- The functions in `leviInducedFunctions H τ`, for a space `τ` of functions on
`H = M(K) M̃^{(n)}(𝔸)`, on which the centre `Z` of `E` acts on the left by a character `ω`: the
intersection with `leviCentralCharacterFunctions ω`. When `τ` is stable under right translation by
`H` and `Z ∩ H` acts on it by `ω`, let `τ_ω` be its extension to `(Z ∩ M̃) H` on which `Z ∩ M̃`
acts by `ω`. Evaluation at the identity identifies the space with the maps `f` from `M̃` to the
space of `τ_ω` satisfying `f(x m) = τ_ω(x) f(m)` for `x ∈ (Z ∩ M̃) H` whose evaluations at the
identity satisfy the regularity conditions of `leviInducedFunctions`. For Takeda's adelic covers
it is, in the same sense as `metaplecticInducedFunctions`, the realization of his
`Π(τ_ω) = Ind_{Z H}^{M̃} τ_ω` by functions on `M̃`. -/
def centralCharacterInducedFunctions
    (τ : Submodule ℂ (coveredLeviRationalPowerSubgroup p B n s hs → ℂ))
    (ω : Subgroup.center E →* ℂˣ) : Submodule ℂ (coveredLevi p B → ℂ) :=
  leviInducedFunctions (coveredLeviRationalPowerSubgroup p B n s hs) τ ⊓
    leviCentralCharacterFunctions ω

variable {A : Type w} [Group A] (ι : A →* E) (hι : ∀ a, p (ι a) = 1) (ε : A →* ℂˣ)

/-- Takeda's global metaplectic tensor product. `W` is a metaplectic tensor product of the
automorphic subrepresentations `V i` of the block covers `GL̃_{r_i}(𝔸)` with respect to a
character `ω` of the centre `Z` of `E` when:

* each `V i` is an automorphic subrepresentation of `GL̃_{r_i}(𝔸)` for the coefficient embedding
  `ι`, the genuine character `ε` and the restricted lift of the rational points;
* there is an irreducible subspace `τ` of `σ = σ₁ ⊗̃ ⋯ ⊗̃ σ_k` under right translation by `H`, on
  which every element of `Z ∩ H` acts by `ω`;
* `W` is an irreducible subspace, under right translation by `M̃`, of
  `centralCharacterInducedFunctions τ ω`, which realizes Takeda's `Π(τ_ω)` for his adelic
  covers. -/
def IsGlobalMetaplecticTensorProduct (hp : IsOpenMap p)
    (V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)) (ω : Subgroup.center E →* ℂˣ)
    (W : Submodule ℂ (coveredLevi p B → ℂ)) : Prop :=
  (∀ i, IsAutomorphicSubrepresentation (coveredBlockProjection p B i)
      (coveredBlockCoefficient p B ι hι i) ε (coveredBlockRationalLift p B s hs i) (B.positive i)
      (coveredBlockProjection_isOpenMap hp i) (V i)) ∧
    ∃ τ : Submodule ℂ (coveredLeviRationalPowerSubgroup p B n s hs → ℂ),
      τ ≤ metaplecticTensorRestriction p B n s hs V ∧ IsIrreducibleRightTranslationInvariant τ ∧
        (∀ (z : Subgroup.center E) (hz : (z : E) ∈ coveredLevi p B)
          (hzH : (⟨z, hz⟩ : coveredLevi p B) ∈ coveredLeviRationalPowerSubgroup p B n s hs),
            ∀ φ ∈ τ, Whittaker.rightTranslation ℂ _ ⟨⟨z, hz⟩, hzH⟩ φ = (ω z : ℂ) • φ) ∧
          W ≤ centralCharacterInducedFunctions p B n s hs τ ω ∧
            IsIrreducibleRightTranslationInvariant W

end Product

section Cuspidal

variable [IsTopologicalGroup E] [CompactSpace (AdeleQuotient K)]

/-- The functions on `M̃` that are cuspidal along every block: for every block `i` and every
`m ∈ M̃`, the function `x ↦ Φ(x m)` on `GL̃_{r_i}(𝔸)` is a continuous function, left invariant
under the restricted lift of `GL_{r_i}(K)`, whose constant terms along the lift family `U i` vanish
for every proper block shape of `GL_{r_i}`. -/
def leviCuspidalFunctions
    (U : ∀ i : Fin B.length,
      UnipotentLiftFamily (coveredBlockProjection p B i) (coveredBlockRationalLift p B s hs i)) :
    Submodule ℂ (coveredLevi p B → ℂ) where
  carrier := {Φ | ∀ (i : Fin B.length) (m : coveredLevi p B),
    (fun x : coveredBlock p B i => Φ ((x : coveredLevi p B) * m)) ∈ cuspidalFunctionsImage (U i)}
  add_mem' := fun {_ _} H₁ H₂ i m => (cuspidalFunctionsImage (U i)).add_mem (H₁ i m) (H₂ i m)
  zero_mem' := fun i _ => (cuspidalFunctionsImage (U i)).zero_mem
  smul_mem' := fun c {_} H i m => (cuspidalFunctionsImage (U i)).smul_mem c (H i m)

end Cuspidal

end Langlands.Covering.GenuineAutomorphic
