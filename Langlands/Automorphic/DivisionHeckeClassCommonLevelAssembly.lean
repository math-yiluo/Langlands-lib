import Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement
import Langlands.Global.AdelicL2CommonLevel
import Langlands.Global.FiniteAdelicGL.CompactConjugateIntegral
import Langlands.Global.FiniteAdelicGL.PadicComparison
import Langlands.GroupScheme.FiniteAlgebraLocalPointTopology

/-! # A common level on a division algebra from levels at the places of `Ω`

Let `E` be a number field, `A` a central simple algebra of dimension `(r + 1)²` over `E` with
unit group scheme `G' = Aˣ`, `Ω` a finite set of finite places and `s` charts
`E_p ⊗[E] A ≃ M_{r+1}(E_p)` at the finite places `p ∉ Ω`. Let `𝒯` be a set of irreducible closed
invariant subspaces of `L²([G'])` such that

* at every finite place `p ∉ Ω`, every member of `𝒯` has a nonzero spherical vector, fixed by
  `GL_{r+1}(𝒪_p)` through the chart `s_p` (as in `HasSphericalHeckeCharacterOn`);
* at every `v ∈ Ω` there is one open subgroup `U_v ≤ G'(E_v)` such that every member of `𝒯` has a
  nonzero vector fixed by `U_v`.

Then one open subgroup `L ≤ G'(𝔸_{E,f})` is such that every member of `𝒯` has a nonzero vector
fixed by `L` (`commonLevel_of_placeLevels`). This is `Langlands.Global.exists_commonLevel`, whose
local hypothesis at a place `p ∉ Ω` asks for vectors fixed by arbitrary compact subgroups of
`G'(E_p)`. Such a vector is obtained by translating the spherical vector: the chart is continuous,
so it sends a compact subgroup to a compact subgroup of `GL_{r+1}(E_p)`, which is conjugate into
`GL_{r+1}(𝒪_p)` (`Langlands.Global.FiniteAdelicGL.exists_conj_mem_localIntegral`).

The proposition `DivisionCommonLevelOfPlaceLevelsStatement` is the same result quantified over all
its data, and `divisionCommonLevelOfPlaceLevels` proves it. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.Automorphic.DiscreteHeckeIsolation

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

local instance divisionAssemblyUnitsIsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

local instance divisionAssemblyUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

/-- The topology of `M_n(E_p)` (the product topology) is its module topology over `E_p`. -/
local instance divisionAssemblyMatrixIsModuleTopology {E : Type} [Field E] [NumberField E]
    (p : Langlands.Global.FinitePlace E) (n : ℕ) :
    IsModuleTopology (FiniteCompletion E p) (Matrix (Fin n) (Fin n) (FiniteCompletion E p)) :=
  inferInstanceAs (IsModuleTopology (FiniteCompletion E p) (Fin n → Fin n → FiniteCompletion E p))

section Translate

variable {G P M V : Type*} [Group G] [Group P] [Group M] [AddCommGroup V] [Module ℂ V]

omit [Group P] [Group M] in
/-- A translate of a nonzero vector is nonzero. -/
theorem apply_ne_zero (ρ : Representation ℂ G V) (a : G) {x : V} (hx : x ≠ 0) : ρ a x ≠ 0 := by
  intro h0
  apply hx
  have := congrArg (ρ a⁻¹) h0
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    map_zero] at this

/-- Let `φ : P → G` be a homomorphism, `c : P ≃ M` an isomorphism and `x` a vector fixed by
`ρ (φ (c⁻¹ k))` for all `k` in a set `K ⊆ M`. If `g⁻¹ c(b) g ∈ K` for all `b` in a subgroup `H`
of `P`, then the translate `ρ (φ (c⁻¹ g)) x` is fixed by `ρ (φ b)` for all `b ∈ H`. -/
theorem apply_fixed_of_conj_mem (ρ : Representation ℂ G V) (φ : P →* G) (c : P ≃* M)
    (K : Set M) (H : Subgroup P) (g : M) (hg : ∀ b ∈ H, g⁻¹ * c b * g ∈ K) {x : V}
    (hx : ∀ k ∈ K, ρ (φ (c.symm k)) x = x) :
    ∀ b ∈ H, ρ (φ b) (ρ (φ (c.symm g)) x) = ρ (φ (c.symm g)) x := by
  intro b hb
  have hk : c ((c.symm g)⁻¹ * (b * c.symm g)) ∈ K := by
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply, mul_assoc] using hg b hb
  have hfix := hx _ hk
  rw [MulEquiv.symm_apply_apply] at hfix
  rw [← Module.End.mul_apply, ← map_mul, ← map_mul,
    ← mul_inv_cancel_left (c.symm g) (b * c.symm g), map_mul, map_mul, Module.End.mul_apply, hfix]

end Translate

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ}

/-- The chart `G'(E_p) ≃ GL_{r+1}(E_p)` at a finite place is continuous. -/
theorem continuous_localChart (p : Langlands.Global.FinitePlace E)
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :
    Continuous (localChart p s) :=
  FiniteAlgebraUnits.continuous_pointChart (Module.finBasis E A) (FiniteCompletion E p) s

variable (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))

/-- The action through the chart at `p` is the right translation by the inserted point. -/
theorem divisionL2LocalAction_apply (p : Langlands.Global.FinitePlace E)
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (k : FiniteLocalGL E (r + 1) p) :
    divisionL2LocalAction hG' p s k = RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
      (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        (.inr p) ((localChart p s).symm k)) := by
  simp only [divisionL2LocalAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- **A vector fixed by a compact subgroup from a spherical vector.** Let `T` be an invariant
subspace of `L²([G'])` containing a nonzero vector fixed by `GL_{r+1}(𝒪_p)` for the action
`divisionL2LocalAction hG' p s` through the chart `s` at the finite place `p`. Then for every
compact subgroup `H` of `G'(E_p)` the subspace `T` contains a nonzero vector fixed by the right
translations by `H` (inserted at `p`). -/
theorem exists_fixed_of_isCompact_of_localIntegral (p : Langlands.Global.FinitePlace E)
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    {T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))}
    (hT : ∀ g, ∀ y ∈ T, RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG' g y ∈ T)
    {x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))}
    (hxT : x ∈ T) (hx0 : x ≠ 0)
    (hx : ∀ k ∈ FiniteAdelicGL.localIntegral E (r + 1) p, divisionL2LocalAction hG' p s k x = x)
    (H : Subgroup (PlaceGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
      (.inr p)))
    (hH : IsCompact (H : Set (PlaceGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr p)))) :
    ∃ y ∈ T, y ≠ 0 ∧ ∀ b ∈ H, RestrictionSplitCentre.canonicalL2RightAction E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
      (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
        (.inr p) b) y = y := by
  let c := localChart p s
  let H' : Subgroup (FiniteLocalGL E (r + 1) p) := H.map c.toMonoidHom
  have hH' : IsCompact (H' : Set (FiniteLocalGL E (r + 1) p)) := by
    rw [Subgroup.coe_map]
    exact hH.image (continuous_localChart p s)
  obtain ⟨g, hg⟩ := FiniteAdelicGL.exists_conj_mem_localIntegral H' hH'
  have hx' : ∀ k ∈ (FiniteAdelicGL.localIntegral E (r + 1) p : Set (FiniteLocalGL E (r + 1) p)),
      RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
        (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
          (.inr p) (c.symm k)) x = x := fun k hk =>
    (congrArg (fun f => f x) (divisionL2LocalAction_apply hG' p s k)).symm.trans (hx k hk)
  exact ⟨_, hT _ x hxT, apply_ne_zero _ _ hx0,
    apply_fixed_of_conj_mem _ _ c _ H g (fun b hb => hg (c b) ⟨b, hb, rfl⟩) hx'⟩

/-- **A common level from levels at the places of `Ω`.** Let `Ω` be a finite set of finite
places, `s` charts `E_p ⊗[E] A ≃ M_{r+1}(E_p)` at the finite places `p ∉ Ω`, and `𝒯` a set of
irreducible closed invariant subspaces of `L²([G'])`. Suppose that every member of `𝒯` has, at
every finite place `p ∉ Ω`, a spherical Hecke character for the action through `s_p`
(`HasSphericalHeckeCharacterOn`), and that for every `v ∈ Ω` some open subgroup `U` of `G'(E_v)`
is such that every member of `𝒯` has a nonzero vector fixed by `U` (inserted at `v`). Then some
open subgroup `L` of `G'(𝔸_{E,f})` is such that every member of `𝒯` has a nonzero vector fixed by
`L` (included with archimedean component `1`). -/
theorem commonLevel_of_placeLevels (Ω : Finset (Langlands.Global.FinitePlace E))
    (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (𝒯 : Set (Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))))))
    (hirr : ∀ T ∈ 𝒯, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG') T)
    (hsph : ∀ T ∈ 𝒯, ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ Ω),
      ∃ χ : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
        HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T χ)
    (hlevel : ∀ v ∈ Ω, ∃ U : Subgroup (PlaceGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v)),
      IsOpen (U : Set (PlaceGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v))) ∧
      ∀ T ∈ 𝒯, ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ U,
        RestrictionSplitCentre.canonicalL2RightAction E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
          (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            (.inr v) b) x = x) :
    ∃ L : Subgroup (FiniteAdelicGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))),
      IsOpen (L : Set (FiniteAdelicGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))) ∧
      ∀ T ∈ 𝒯, ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ L,
        RestrictionSplitCentre.canonicalL2RightAction E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
          (AdelicGroupPoints.ofFinite E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) b) x = x := by
  classical
  let U : ∀ v : Langlands.Global.FinitePlace E, Subgroup (PlaceGroupPoints E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v)) := fun v =>
    if hv : v ∈ Ω then (hlevel v hv).choose else ⊤
  have hUv : ∀ v (hv : v ∈ Ω), U v = (hlevel v hv).choose := fun v hv => by simp only [U, hv, ↓reduceDIte]
  refine exists_commonLevel hG' 𝒯 hirr Ω U (fun v hv => ?_) (fun T hT v H hH hHU => ?_)
  · rw [hUv v hv]
    exact (hlevel v hv).choose_spec.1
  by_cases hv : v ∈ Ω
  · obtain ⟨x, hxT, hx0, hx⟩ := (hlevel v hv).choose_spec.2 T hT
    refine ⟨x, hxT, hx0, fun b hb => hx b ?_⟩
    rw [← hUv v hv]
    exact hHU hv hb
  · obtain ⟨χ, ⟨x, hxT, hx0⟩, -⟩ := hsph T hT v hv
    refine exists_fixed_of_isCompact_of_localIntegral hG' v (s v hv) (hirr T hT).2.2.1 hxT
      (fun h0 => hx0 (Subtype.ext (Subtype.ext h0))) (fun k hk => ?_) H hH
    have hk' : k ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField v) r := by
      rw [← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup E v r]
      exact hk
    exact congrArg Subtype.val (x.2 ⟨k, hk'⟩)

/-- **A common level from levels at the places of `Ω`**, as a proposition: the statement of
`commonLevel_of_placeLevels`, quantified over the number field `E`, the algebra `A`, `r`, `hG'`,
`Ω`, the charts `s` and the set `𝒯`. For every number field `E`, finite-dimensional `E`-algebra
`A` whose unit group scheme `G'` is connected reductive, finite set `Ω` of finite places, charts
`s_p : E_p ⊗[E] A ≃ M_{r+1}(E_p)` at the finite places `p ∉ Ω` and set `𝒯` of irreducible closed
invariant subspaces of `L²([G'])`: if every member of `𝒯` has a spherical Hecke character for the
action through `s_p` at every finite place `p ∉ Ω`, and for every `v ∈ Ω` some open subgroup of
`G'(E_v)` fixes a nonzero vector of every member of `𝒯`, then some open subgroup of
`G'(𝔸_{E,f})` fixes a nonzero vector of every member of `𝒯`. -/
def DivisionCommonLevelOfPlaceLevelsStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A] [FiniteDimensional E A]
    (r : ℕ) (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
    (Ω : Finset (Langlands.Global.FinitePlace E))
    (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ Ω →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (𝒯 : Set (Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))),
    (∀ T ∈ 𝒯, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG') T) →
    (∀ T ∈ 𝒯, ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ Ω),
      ∃ χ : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ,
        HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T χ) →
    (∀ v ∈ Ω, ∃ U : Subgroup (PlaceGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v)),
      IsOpen (U : Set (PlaceGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (.inr v))) ∧
      ∀ T ∈ 𝒯, ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ U,
        RestrictionSplitCentre.canonicalL2RightAction E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
          (AdelicGroupPoints.ofPlace E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))
            (.inr v) b) x = x) →
    ∃ L : Subgroup (FiniteAdelicGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A))),
      IsOpen (L : Set (FiniteAdelicGroupPoints E
        (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))) ∧
      ∀ T ∈ 𝒯, ∃ x ∈ T, x ≠ 0 ∧ ∀ b ∈ L,
        RestrictionSplitCentre.canonicalL2RightAction E
          (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) centralSplitTorusCharacter hG'
          (AdelicGroupPoints.ofFinite E
            (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) b) x = x

/-- The proof of `DivisionCommonLevelOfPlaceLevelsStatement`, by `commonLevel_of_placeLevels`. -/
theorem divisionCommonLevelOfPlaceLevels : DivisionCommonLevelOfPlaceLevelsStatement :=
  fun _ _ _ _ _ _ _ _ hG' Ω s 𝒯 hirr hsph hlevel =>
    commonLevel_of_placeLevels hG' Ω s 𝒯 hirr hsph hlevel

end Langlands.Automorphic.DivisionHeckeClass
