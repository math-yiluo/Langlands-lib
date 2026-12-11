import Langlands.Shimura.Unitary.HarrisClozelProductStableMatching
import Langlands.Shimura.Unitary.HarrisClozelStableMatchingTransport
import Langlands.Shimura.Unitary.HarrisClozelPlaceTensorTopology
import Langlands.Shimura.Unitary.HarrisClozelDivisionRationalGoodPlaces

/-! # Stable fibre matching at a rational prime from the places of `E` above it -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.Shimura.KottwitzLocal
open scoped TensorProduct CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Shimura.HarrisClozel

section Fixed

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Type*} [Group H] [TopologicalSpace H]
  {G₂ : Type*} [Group G₂] [TopologicalSpace G₂] {H₂ : Type*} [Group H₂] [TopologicalSpace H₂]
  {θ : G →* G} {j : H →* G} {θ₂ : G₂ →* G₂} {j₂ : H₂ →* G₂}

/-- Two embeddings onto the fixed points of twists intertwined by `eG` give isomorphic topological
groups: `u ↦ j₂⁻¹ (eG (j u))`. -/
def fixedPointsContinuousEquiv (eG : G ≃ₜ* G₂) (hθe : ∀ x, eG (θ x) = θ₂ (eG x))
    (hj : IsEmbedding j) (hrange : ∀ c, θ c = c → ∃ u, j u = c) (hjθ : ∀ u, θ (j u) = j u)
    (hj₂ : IsEmbedding j₂) (hrange₂ : ∀ c, θ₂ c = c → ∃ u, j₂ u = c)
    (hjθ₂ : ∀ u, θ₂ (j₂ u) = j₂ u) : H ≃ₜ* H₂ where
  toFun u := (Equiv.ofInjective j₂ hj₂.injective).symm
    ⟨eG (j u), Set.mem_range.2 (hrange₂ _ (by rw [← hθe, hjθ]))⟩
  invFun h := (Equiv.ofInjective j hj.injective).symm
    ⟨eG.symm (j₂ h), Set.mem_range.2 (hrange _ (by
      apply eG.injective
      rw [hθe, eG.apply_symm_apply, hjθ₂]))⟩
  left_inv u := by
    apply hj.injective
    rw [Equiv.apply_ofInjective_symm hj.injective]
    change eG.symm (j₂ ((Equiv.ofInjective j₂ hj₂.injective).symm _)) = j u
    rw [Equiv.apply_ofInjective_symm hj₂.injective, eG.symm_apply_apply]
  right_inv h := by
    apply hj₂.injective
    rw [Equiv.apply_ofInjective_symm hj₂.injective]
    change eG (j ((Equiv.ofInjective j hj.injective).symm _)) = j₂ h
    rw [Equiv.apply_ofInjective_symm hj.injective, eG.apply_symm_apply]
  map_mul' u v := by
    apply hj₂.injective
    rw [map_mul j₂, Equiv.apply_ofInjective_symm hj₂.injective,
      Equiv.apply_ofInjective_symm hj₂.injective, Equiv.apply_ofInjective_symm hj₂.injective]
    simp only [map_mul]
  continuous_toFun := by
    apply hj₂.continuous_iff.mpr
    have h : (j₂ ∘ fun u => (Equiv.ofInjective j₂ hj₂.injective).symm
        ⟨eG (j u), Set.mem_range.2 (hrange₂ _ (by rw [← hθe, hjθ]))⟩) = fun u => eG (j u) :=
      funext fun u => Equiv.apply_ofInjective_symm hj₂.injective _
    rw [h]
    exact eG.continuous.comp hj.continuous
  continuous_invFun := by
    apply hj.continuous_iff.mpr
    have h : (j ∘ fun h => (Equiv.ofInjective j hj.injective).symm
        ⟨eG.symm (j₂ h), Set.mem_range.2 (hrange _ (by
          apply eG.injective
          rw [hθe, eG.apply_symm_apply, hjθ₂]))⟩) = fun h => eG.symm (j₂ h) :=
      funext fun h => Equiv.apply_ofInjective_symm hj.injective _
    rw [h]
    exact eG.symm.continuous.comp hj₂.continuous

theorem fixedPointsContinuousEquiv_apply (eG : G ≃ₜ* G₂) (hθe : ∀ x, eG (θ x) = θ₂ (eG x))
    (hj : IsEmbedding j) (hrange : ∀ c, θ c = c → ∃ u, j u = c) (hjθ : ∀ u, θ (j u) = j u)
    (hj₂ : IsEmbedding j₂) (hrange₂ : ∀ c, θ₂ c = c → ∃ u, j₂ u = c)
    (hjθ₂ : ∀ u, θ₂ (j₂ u) = j₂ u) (u : H) :
    j₂ (fixedPointsContinuousEquiv eG hθe hj hrange hjθ hj₂ hrange₂ hjθ₂ u) = eG (j u) :=
  Equiv.apply_ofInjective_symm hj₂.injective _

end Fixed

section Factors

variable {κ : Type*} [DecidableEq κ] {G : κ → Type*} [∀ i, Group (G i)]
  {θ : ∀ i, G i →* G i} {p : ∀ i, G i}

/-- An involutive product twist has involutive factors. -/
theorem involutive_of_piTwist (hθ : ∀ c, piTwist θ (piTwist θ c) = c) (i : κ) (c : G i) :
    θ i (θ i c) = c := by
  have h := congrFun (hθ (Pi.mulSingle i c)) i
  simpa only [piTwist_apply, Pi.mulSingle_eq_same] using h

/-- A point fixed by a product twist has fixed components. -/
theorem fix_of_piTwist (hp : piTwist θ p = p) (i : κ) : θ i (p i) = p i :=
  congrFun hp i

private theorem commute_mulSingle {i : κ} {c : G i} (hc : Commute c (p i)) :
    Commute (Pi.mulSingle i c) p := by
  change Pi.mulSingle i c * p = p * Pi.mulSingle i c
  funext k
  by_cases hk : k = i
  · subst hk
    simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using hc.eq
  · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne hk, one_mul, mul_one]

/-- If the elements commuting with `p` commute with each other, the same holds in each factor. -/
theorem commute_of_pi_commute (hC : ∀ c d : ∀ i, G i, Commute c p → Commute d p → Commute c d)
    (i : κ) (c d : G i) (hc : Commute c (p i)) (hd : Commute d (p i)) : Commute c d := by
  have h := congrFun (hC _ _ (commute_mulSingle hc) (commute_mulSingle hd)).eq i
  have h' : c * d = d * c := by simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using h
  exact h'

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

/-- A continuous product twist has continuous factors. -/
theorem continuous_of_continuous_piTwist (h : Continuous (piTwist θ)) (i : κ) :
    Continuous (θ i) := by
  have hf : (θ i : G i → G i) = fun c => piTwist θ (Pi.mulSingle i c) i := by
    funext c
    simp only [piTwist_apply, Pi.mulSingle_eq_same]
  rw [hf]
  exact (continuous_apply i).comp (h.comp (continuous_mulSingle i))

theorem isEmbedding_mulSingle (i : κ) : IsEmbedding (Pi.mulSingle i : G i → ∀ k, G k) :=
  Function.LeftInverse.isEmbedding (f := fun x => x i) (fun c => Pi.mulSingle_eq_same i c)
    (continuous_apply i) (continuous_mulSingle i)

/-- A factor of a Hausdorff product of groups is Hausdorff. -/
theorem t2Space_factor [T2Space (∀ i, G i)] (i : κ) : T2Space (G i) :=
  (isEmbedding_mulSingle i).t2Space

/-- A factor of a second countable product of groups is second countable. -/
theorem secondCountableTopology_factor [SecondCountableTopology (∀ i, G i)] (i : κ) :
    SecondCountableTopology (G i) :=
  (isEmbedding_mulSingle i).secondCountableTopology

/-- A factor of a locally compact Hausdorff product of groups is locally compact. -/
theorem locallyCompactSpace_factor [T2Space (∀ i, G i)] [LocallyCompactSpace (∀ i, G i)]
    (i : κ) : LocallyCompactSpace (G i) := by
  have _ : ∀ k, T2Space (G k) := t2Space_factor
  have hrange : Set.range (Pi.mulSingle i : G i → ∀ k, G k) =
      ⋂ k ∈ ({i}ᶜ : Set κ), {x | x k = 1} := by
    ext x
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, rfl⟩ k hk
      exact Pi.mulSingle_eq_of_ne hk c
    · intro h
      refine ⟨x i, funext fun k => ?_⟩
      by_cases hk : k = i
      · subst hk
        exact Pi.mulSingle_eq_same k (x k)
      · rw [Pi.mulSingle_eq_of_ne hk, h k hk]
  have hcl : IsClosed (Set.range (Pi.mulSingle i : G i → ∀ k, G k)) := by
    rw [hrange]
    exact isClosed_biInter fun k _ => isClosed_eq (continuous_apply k) continuous_const
  exact (IsClosedEmbedding.mk (isEmbedding_mulSingle i) hcl).locallyCompactSpace

end Factors

section Reps

variable {G : Type*} [Group G] {θ : G →* G}

private theorem isTwistedConjugate_refl' (x : G) : IsTwistedConjugate ⊤ θ x x :=
  ⟨1, Subgroup.mem_top _, by simp⟩

private theorem isTwistedConjugate_symm' {x y : G}
    (h : IsTwistedConjugate ⊤ θ x y) : IsTwistedConjugate ⊤ θ y x := by
  obtain ⟨g, -, hg⟩ := h
  refine ⟨g⁻¹, Subgroup.mem_top _, ?_⟩
  rw [← hg]
  simp only [map_inv]
  group

private theorem isTwistedConjugate_trans' {x y z : G}
    (h₁ : IsTwistedConjugate ⊤ θ x y) (h₂ : IsTwistedConjugate ⊤ θ y z) :
    IsTwistedConjugate ⊤ θ x z := by
  obtain ⟨g, -, hg⟩ := h₁
  obtain ⟨k, -, hk⟩ := h₂
  refine ⟨g * k, Subgroup.mem_top _, ?_⟩
  rw [← hk, ← hg]
  simp only [map_mul]
  group

/-- **Representatives from a finite cover.** If finitely many points of `X` meet every twisted
class of `X`, the twisted classes of `X` have a system of representatives. -/
theorem nonempty_conjugacyRepresentatives_of_cover {X : Set G} {N : ℕ} (c : Fin N → X)
    (hc : ∀ x : X, ∃ k, IsTwistedConjugate ⊤ θ (c k : G) x) :
    Nonempty (ConjugacyRepresentatives θ X) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun k =>
    ∀ k' : Fin N, k' < k → ¬ IsTwistedConjugate ⊤ θ (c k' : G) (c k : G)
  -- every index is conjugate to an index of `S`
  have hmin : ∀ k, ∃ k₀ ∈ S, IsTwistedConjugate ⊤ θ (c k₀ : G) (c k : G) := by
    intro k
    let T : Finset (Fin N) := Finset.univ.filter fun k' =>
      IsTwistedConjugate ⊤ θ (c k' : G) (c k : G)
    have hT : T.Nonempty := ⟨k, by simp [T, isTwistedConjugate_refl']⟩
    refine ⟨T.min' hT, ?_, (Finset.mem_filter.1 (T.min'_mem hT)).2⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k' hk' hconj => ?_⟩
    have hk'T : k' ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      isTwistedConjugate_trans' hconj (Finset.mem_filter.1 (T.min'_mem hT)).2⟩
    exact absurd (T.min'_le k' hk'T) (not_le.2 hk')
  let e := S.equivFin
  refine ⟨⟨S.card, fun l => c (e.symm l), ?_, ?_⟩⟩
  · intro x
    obtain ⟨k, hk⟩ := hc x
    obtain ⟨k₀, hk₀, hconj⟩ := hmin k
    exact ⟨e ⟨k₀, hk₀⟩, by
      rw [Equiv.symm_apply_apply]
      exact isTwistedConjugate_trans' hconj hk⟩
  · intro l l' h
    apply e.symm.injective
    apply Subtype.ext
    have h₁ := (Finset.mem_filter.1 (e.symm l).2).2
    have h₂ := (Finset.mem_filter.1 (e.symm l').2).2
    rcases lt_trichotomy ((e.symm l : Fin N)) (e.symm l') with hlt | heq | hgt
    · exact absurd h (h₂ _ hlt)
    · exact heq
    · exact absurd (isTwistedConjugate_symm' h) (h₁ _ hgt)

end Reps

section FactorReps

/-- **Factor representatives from product representatives.** Let `Θ` act on `Π i, G i`
componentwise through the `θ i`, and let `Y` be the product of the sets `X i`. If `Y` contains a
point and its twisted classes have a system of representatives, so do the twisted classes of each
`X i`: the `i`-th components of the representatives meet every class of `X i`. -/
theorem nonempty_factorRepresentatives {m : ℕ} {G : Fin m → Type*} [∀ i, Group (G i)]
    {Θ : (∀ i, G i) →* ∀ i, G i} {θ : ∀ i, G i →* G i} (hΘ : ∀ x i, Θ x i = θ i (x i))
    {X : ∀ i, Set (G i)} {Y : Set (∀ i, G i)} (hY : ∀ y, y ∈ Y ↔ ∀ i, y i ∈ X i)
    {y : ∀ i, G i} (hy : y ∈ Y) (r : ConjugacyRepresentatives Θ Y) (i : Fin m) :
    Nonempty (ConjugacyRepresentatives (θ i) (X i)) := by
  refine nonempty_conjugacyRepresentatives_of_cover
    (fun k => (⟨(r.rep k : ∀ i, G i) i, (hY _).1 (r.rep k).2 i⟩ : X i)) fun z => ?_
  have hz : Function.update y i (z : G i) ∈ Y := by
    refine (hY _).2 fun k => ?_
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
      exact z.2
    · rw [Function.update_of_ne hk]
      exact (hY _).1 hy k
  obtain ⟨k, hk⟩ := r.covers ⟨_, hz⟩
  refine ⟨k, ?_⟩
  have h := (isTwistedConjugate_pi_iff hΘ _ _).1 hk i
  simpa only [Function.update_self] using h

/-- The hypothesis that the elements commuting with `p` commute with each other is carried along
an isomorphism of groups. -/
theorem commute_of_commute_mulEquiv {G G₂ : Type*} [Group G] [Group G₂] (e : G ≃* G₂) {p : G}
    (hC : ∀ c d : G, Commute c p → Commute d p → Commute c d) (c d : G₂)
    (hc : Commute c (e p)) (hd : Commute d (e p)) : Commute c d := by
  have hc' : Commute (e.symm c) p := by simpa only [MulEquiv.symm_apply_apply] using hc.map e.symm
  have hd' : Commute (e.symm d) p := by simpa only [MulEquiv.symm_apply_apply] using hd.map e.symm
  simpa only [MulEquiv.apply_symm_apply] using (hC _ _ hc' hd').map e

/-- Reindexing a product of topological groups along a bijection of the index sets. -/
def piReindexEquiv {ι₀ κ : Type*} {X : κ → Type*} [∀ k, Group (X k)] [∀ k, TopologicalSpace (X k)]
    (σ : ι₀ ≃ κ) : (∀ k, X k) ≃ₜ* ∀ i, X (σ i) where
  toEquiv := (Equiv.piCongrLeft X σ).symm
  map_mul' _ _ := rfl
  continuous_toFun := (Homeomorph.piCongrLeft (Y := X) σ).symm.continuous
  continuous_invFun := (Homeomorph.piCongrLeft (Y := X) σ).continuous

@[simp] theorem piReindexEquiv_apply {ι₀ κ : Type*} {X : κ → Type*} [∀ k, Group (X k)]
    [∀ k, TopologicalSpace (X k)] (σ : ι₀ ≃ κ) (x : ∀ k, X k) (i : ι₀) :
    piReindexEquiv σ x i = x (σ i) := rfl

end FactorReps

section PlaceTensor

open Langlands.Global.AdelicFunctoriality IsDedekindDomain

variable {F K A : Type*} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]
  [Ring A] [Algebra F A] [Algebra K A] [IsScalarTower F K A]

/-- The decomposition `F_𝔭 ⊗_F A ≃ Π_{w ∣ 𝔭} K_w ⊗_K A` carries the scalar extension of an
involution of `A` over `F` to the scalar extensions of an involution over `K` with the same
values. -/
theorem placeTensorEquiv_baseChange (𝔭 : HeightOneSpectrum (NumberField.RingOfIntegers F))
    (τ : AlgebraInvolution K A) (τF : AlgebraInvolution F A) (hτ : ∀ a, τF a = τ a)
    (z : 𝔭.adicCompletion F ⊗[F] A) (w : FinitePlacesAbove K 𝔭) :
    Langlands.Shimura.PlaceTensor.placeTensorEquiv 𝔭 A (τF.baseChange (𝔭.adicCompletion F) z) w =
      τ.baseChange (w.1.adicCompletion K)
        (Langlands.Shimura.PlaceTensor.placeTensorEquiv 𝔭 A z w) := by
  induction z using TensorProduct.inductionOn with
  | tmul x a =>
    rw [AlgebraInvolution.baseChange_tmul, Langlands.Shimura.PlaceTensor.placeTensorEquiv_tmul,
      Langlands.Shimura.PlaceTensor.placeTensorEquiv_tmul, AlgebraInvolution.baseChange_tmul, hτ]
  | add x y hx hy =>
    rw [AlgebraInvolution.apply_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply,
      AlgebraInvolution.apply_add]

theorem placeTensorEquiv_one_tmul (𝔭 : HeightOneSpectrum (NumberField.RingOfIntegers F)) (a : A)
    (w : FinitePlacesAbove K 𝔭) :
    Langlands.Shimura.PlaceTensor.placeTensorEquiv 𝔭 A ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] a) w =
      (1 : w.1.adicCompletion K) ⊗ₜ[K] a := by
  rw [Langlands.Shimura.PlaceTensor.placeTensorEquiv_tmul, map_one]

end PlaceTensor

namespace PlaceFactor

variable {E A : Type} [Field E] [NumberField E] [Ring A] [Algebra E A]

/-- The module topology of `E_u ⊗_E A` over the completion `E_u` at a finite place `u` of `E`. -/
scoped instance topologicalSpace (u : FinitePlace E) :
    TopologicalSpace (u.adicCompletion E ⊗[E] A) :=
  moduleTopology (u.adicCompletion E) _

scoped instance isModuleTopology (u : FinitePlace E) :
    IsModuleTopology (u.adicCompletion E) (u.adicCompletion E ⊗[E] A) := ⟨rfl⟩

scoped instance isTopologicalRing [FiniteDimensional E A] (u : FinitePlace E) :
    IsTopologicalRing (u.adicCompletion E ⊗[E] A) :=
  IsModuleTopology.isTopologicalRing (u.adicCompletion E) _

/-- The Borel σ-algebra of the units of `E_u ⊗_E A`. -/
scoped instance measurableSpace (u : FinitePlace E) :
    MeasurableSpace (u.adicCompletion E ⊗[E] A)ˣ :=
  borel _

scoped instance borelSpace (u : FinitePlace E) : BorelSpace (u.adicCompletion E ⊗[E] A)ˣ :=
  ⟨rfl⟩

scoped instance unitaryBorelSpace (τ : Langlands.Shimura.AlgebraInvolution E A)
    (u : FinitePlace E) : BorelSpace (τ.baseChange (u.adicCompletion E)).unitary :=
  Subtype.borelSpace ((τ.baseChange (u.adicCompletion E)).unitary :
    Set (u.adicCompletion E ⊗[E] A)ˣ)

end PlaceFactor

open scoped PlaceFactor

section PlaceFactors

open Langlands.Global.AdelicFunctoriality

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

private local instance (v : Place ℚ) : TopologicalSpace (placeCompletion ℚ v ⊗[ℚ] A) :=
  moduleTopology (placeCompletion ℚ v) _
private local instance (v : Place ℚ) : IsModuleTopology (placeCompletion ℚ v)
    (placeCompletion ℚ v ⊗[ℚ] A) := ⟨rfl⟩

/-- The twist `x ↦ σ_u(x)⁻¹` of `(E_u ⊗_E A)ˣ`, for the scalar extension `σ_u` of the involution
of `D` to the completion `E_u` at a finite place `u` of `E`. -/
def placeFactorTwist (u : FinitePlace E) :
    (u.adicCompletion E ⊗[E] A)ˣ →* (u.adicCompletion E ⊗[E] A)ˣ :=
  (D.involution.baseChange (u.adicCompletion E)).inverseUnits.toMonoidHom

/-- The point `1 ⊗ a` of `(E_u ⊗_E A)ˣ`. -/
def placeFactorPoint (u : FinitePlace E) : Aˣ →* (u.adicCompletion E ⊗[E] A)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight :
    A →ₐ[E] u.adicCompletion E ⊗[E] A).toMonoidHom

theorem placeFactorTwist_involutive (u : FinitePlace E) (c : (u.adicCompletion E ⊗[E] A)ˣ) :
    placeFactorTwist D u (placeFactorTwist D u c) = c :=
  (D.involution.baseChange (u.adicCompletion E)).inverseUnits.left_inv c

theorem placeFactorTwist_point {a : Aˣ} (ha : a ∈ D.involution.unitary) (u : FinitePlace E) :
    placeFactorTwist D u (placeFactorPoint u a) = placeFactorPoint u a := by
  apply Units.ext
  have h : (a : A) = D.involution ((a⁻¹ : Aˣ) : A) := congrArg Units.val ha
  change D.involution.baseChange (u.adicCompletion E)
      ((1 : u.adicCompletion E) ⊗ₜ[E] ((a⁻¹ : Aˣ) : A)) = (1 : u.adicCompletion E) ⊗ₜ[E] (a : A)
  rw [AlgebraInvolution.baseChange_tmul, ← h]

/-- The points of the unitary group `U_u` are fixed by the twist. -/
theorem placeFactorTwist_unitary (u : FinitePlace E)
    (x : (D.involution.baseChange (u.adicCompletion E)).unitary) :
    placeFactorTwist D u (x : (u.adicCompletion E ⊗[E] A)ˣ) = x :=
  x.2.symm

/-- The fixed points of the twist are the points of the unitary group `U_u`. -/
theorem exists_placeFactorUnitary_eq (u : FinitePlace E) (c : (u.adicCompletion E ⊗[E] A)ˣ)
    (hc : placeFactorTwist D u c = c) :
    ∃ x : (D.involution.baseChange (u.adicCompletion E)).unitary,
      (D.involution.baseChange (u.adicCompletion E)).unitary.subtype x = c :=
  ⟨⟨c, hc.symm⟩, rfl⟩

variable [FiniteDimensional E A]

/-- `G_ℚ(ℚ_q) ≃ Π_{u ∣ q} (E_u ⊗_E A)ˣ` as topological groups, for a prime `q` and the places
`u` of `E` above it. -/
def placeFactorsEquiv (q : FinitePlace ℚ) :
    PlaceGroupPoints ℚ GQ (.inr q) ≃ₜ*
      ∀ u : FinitePlacesAbove E q, (u.1.adicCompletion E ⊗[E] A)ˣ :=
  (show PlaceGroupPoints ℚ GQ (.inr q) ≃ₜ* (placeCompletion ℚ (.inr q) ⊗[ℚ] A)ˣ from
    FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis
      (R := placeCompletion ℚ (.inr q))).trans
    (Langlands.Shimura.PlaceTensor.placeUnitsContinuousEquiv (E := ℚ) (F := E) (A := A) q)

theorem placeFactorsEquiv_val (q : FinitePlace ℚ) (x : PlaceGroupPoints ℚ GQ (.inr q))
    (u : FinitePlacesAbove E q) :
    ((placeFactorsEquiv D q x u : (u.1.adicCompletion E ⊗[E] A)ˣ) :
        u.1.adicCompletion E ⊗[E] A) =
      Langlands.Shimura.PlaceTensor.placeTensorEquiv q A
        (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ (.inr q)) x).val
        u :=
  rfl

/-- The decomposition carries the twist of `G_ℚ(ℚ_q)` to the twists of the factors. -/
theorem placeFactorsEquiv_twist (q : FinitePlace ℚ) (x : PlaceGroupPoints ℚ GQ (.inr q))
    (u : FinitePlacesAbove E q) :
    placeFactorsEquiv D q (divisionRationalLocalTwist D (.inr q) x) u =
      placeFactorTwist D u.1 (placeFactorsEquiv D q x u) := by
  apply Units.ext
  rw [placeFactorsEquiv_val, affinePointsEquiv_divisionRationalLocalTwist]
  change _ = D.involution.baseChange (u.1.adicCompletion E)
    (((placeFactorsEquiv D q x u)⁻¹ : (u.1.adicCompletion E ⊗[E] A)ˣ) :
      u.1.adicCompletion E ⊗[E] A)
  rw [← Pi.inv_apply, ← map_inv, placeFactorsEquiv_val, map_inv]
  exact placeTensorEquiv_baseChange q D.involution D.rationalInvolution (fun _ => rfl) _ u

/-- The decomposition carries the point `1 ⊗ a` of `G_ℚ(ℚ_q)` to the points `1 ⊗ a` of the
factors. -/
theorem placeFactorsEquiv_point (q : FinitePlace ℚ) (a : Aˣ) (u : FinitePlacesAbove E q) :
    placeFactorsEquiv D q (divisionRationalLocalPoint D (.inr q) a) u = placeFactorPoint u.1 a := by
  apply Units.ext
  rw [placeFactorsEquiv_val, coe_affinePointsEquiv_divisionRationalLocalPoint]
  exact placeTensorEquiv_one_tmul q (a : A) u

include D in
/-- **Regularity at the places of `E`.** If `a` is regular, the elements of `(E_u ⊗_E A)ˣ`
commuting with `1 ⊗ a` commute with each other, at every place `u` of `E` above a prime. -/
theorem commute_placeFactorPoint {a : Aˣ} (hreg : JacquetLanglands.IsRegular F A a)
    (q : FinitePlace ℚ) (u : FinitePlacesAbove E q) (c d : (u.1.adicCompletion E ⊗[E] A)ˣ)
    (hc : Commute c (placeFactorPoint u.1 a)) (hd : Commute d (placeFactorPoint u.1 a)) :
    Commute c d := by
  classical
  refine commute_of_pi_commute (p := fun u : FinitePlacesAbove E q => placeFactorPoint u.1 a)
    (fun c d hc hd => ?_) u c d hc hd
  have hP : placeFactorsEquiv D q (divisionRationalLocalPoint D (.inr q) a) =
      fun u : FinitePlacesAbove E q => placeFactorPoint u.1 a :=
    funext (placeFactorsEquiv_point D q a)
  rw [← hP] at hc hd
  exact commute_of_commute_mulEquiv (placeFactorsEquiv D q).toMulEquiv
    (commute_of_commute_divisionRationalLocalPoint D hreg (.inr q)) c d hc hd

/-- `G_ℚ(ℚ_q) ≃ Π_{i < m} (E_{σ i} ⊗_E A)ˣ` for an enumeration `σ` of the places of `E` above
`q`. -/
def placeFactorsFinEquiv (q : FinitePlace ℚ) {m : ℕ} (σ : Fin m ≃ FinitePlacesAbove E q) :
    PlaceGroupPoints ℚ GQ (.inr q) ≃ₜ* ∀ i : Fin m, ((σ i).1.adicCompletion E ⊗[E] A)ˣ :=
  (placeFactorsEquiv D q).trans
    (piReindexEquiv (X := fun u : FinitePlacesAbove E q => (u.1.adicCompletion E ⊗[E] A)ˣ) σ)

theorem placeFactorsFinEquiv_apply (q : FinitePlace ℚ) {m : ℕ}
    (σ : Fin m ≃ FinitePlacesAbove E q) (x : PlaceGroupPoints ℚ GQ (.inr q)) (i : Fin m) :
    placeFactorsFinEquiv D q σ x i = placeFactorsEquiv D q x (σ i) :=
  rfl

theorem placeFactorsFinEquiv_twist (q : FinitePlace ℚ) {m : ℕ}
    (σ : Fin m ≃ FinitePlacesAbove E q) (x : PlaceGroupPoints ℚ GQ (.inr q)) :
    placeFactorsFinEquiv D q σ (divisionRationalLocalTwist D (.inr q) x) =
      piTwist (fun i => placeFactorTwist D (σ i).1) (placeFactorsFinEquiv D q σ x) :=
  funext fun i => placeFactorsEquiv_twist D q x (σ i)

theorem placeFactorsFinEquiv_point (q : FinitePlace ℚ) {m : ℕ}
    (σ : Fin m ≃ FinitePlacesAbove E q) (a : Aˣ) :
    placeFactorsFinEquiv D q σ (divisionRationalLocalPoint D (.inr q) a) =
      fun i => placeFactorPoint (σ i).1 a :=
  funext fun i => placeFactorsEquiv_point D q a (σ i)

/-- `G₀(ℚ_q) ≃ Π_{i < m} U_{σ i}`: the decomposition restricted to the fixed points of the
twists. -/
def placeFactorsUnitaryEquiv (q : FinitePlace ℚ) {m : ℕ} (σ : Fin m ≃ FinitePlacesAbove E q) :
    PlaceGroupPoints ℚ G₀ (.inr q) ≃ₜ*
      ∀ i : Fin m, (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary :=
  fixedPointsContinuousEquiv (j₂ := piMapHom fun i =>
      (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary.subtype)
    (placeFactorsFinEquiv D q σ) (placeFactorsFinEquiv_twist D q σ)
    ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ (.inr q))
      (unitaryDivisionInclusion D)).isEmbedding
    (exists_unitaryDivisionInclusion_eq_of_twist D _)
    (divisionRationalLocalTwist_unitaryDivisionInclusion D _)
    (isEmbedding_piMapHom fun _ => IsEmbedding.subtypeVal)
    (pi_range_of_range fun i => exists_placeFactorUnitary_eq D (σ i).1)
    (piMapHom_fixed fun i => placeFactorTwist_unitary D (σ i).1)

theorem placeFactorsUnitaryEquiv_apply (q : FinitePlace ℚ) {m : ℕ}
    (σ : Fin m ≃ FinitePlacesAbove E q) (u : PlaceGroupPoints ℚ G₀ (.inr q)) (i : Fin m) :
    ((placeFactorsUnitaryEquiv D q σ u i : (D.involution.baseChange
        ((σ i).1.adicCompletion E)).unitary) : ((σ i).1.adicCompletion E ⊗[E] A)ˣ) =
      placeFactorsFinEquiv D q σ ((G₀).affinePointsTarget (unitaryDivisionInclusion D)
        (placeCompletion ℚ (.inr q)) u) i :=
  congrFun (fixedPointsContinuousEquiv_apply (j₂ := piMapHom fun i =>
      (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary.subtype)
    (placeFactorsFinEquiv D q σ) (placeFactorsFinEquiv_twist D q σ)
    ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ (.inr q))
      (unitaryDivisionInclusion D)).isEmbedding
    (exists_unitaryDivisionInclusion_eq_of_twist D _)
    (divisionRationalLocalTwist_unitaryDivisionInclusion D _)
    (isEmbedding_piMapHom fun _ => IsEmbedding.subtypeVal)
    (pi_range_of_range fun i => exists_placeFactorUnitary_eq D (σ i).1)
    (piMapHom_fixed fun i => placeFactorTwist_unitary D (σ i).1) u) i

/-- **Stable matching at a place of `E`.** For a place `u` of `E` above the prime `q`, the
functions `φ` on `(E_u ⊗_E A)ˣ` and `f` on `U_u` match stably on the fibre
`{y | y σ_u(y)⁻¹ = 1 ⊗ a}` for the measures `mG` and `mG'`, for every point `y₀` of the fibre, all
representatives of its twisted classes, all representatives of the conjugacy classes of `U_u`
conjugate to `1 ⊗ a` in `(E_u ⊗_E A)ˣ` and all conjugating elements. -/
def IsPlaceFactorStableMatching {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (q : FinitePlace ℚ) (u : FinitePlacesAbove E q)
    (mG : Measure (u.1.adicCompletion E ⊗[E] A)ˣ)
    (mG' : Measure (D.involution.baseChange (u.1.adicCompletion E)).unitary)
    (φ : (u.1.adicCompletion E ⊗[E] A)ˣ → ℂ)
    (f : (D.involution.baseChange (u.1.adicCompletion E)).unitary → ℂ) : Prop :=
  ∀ {y₀ : (u.1.adicCompletion E ⊗[E] A)ˣ}
    (hy₀ : y₀ ∈ twistedNormFibre (placeFactorTwist D u.1) (placeFactorPoint u.1 a))
    (rD : ConjugacyRepresentatives (placeFactorTwist D u.1)
      (twistedNormFibre (placeFactorTwist D u.1) (placeFactorPoint u.1 a)))
    (rU : ConjugacyRepresentatives
      (MonoidHom.id (D.involution.baseChange (u.1.adicCompletion E)).unitary)
      (conjugateStableSet (D.involution.baseChange (u.1.adicCompletion E)).unitary.subtype
        (placeFactorPoint u.1 a)))
    (gU : Fin rU.count → (u.1.adicCompletion E ⊗[E] A)ˣ)
    (hgU : ∀ l, (D.involution.baseChange (u.1.adicCompletion E)).unitary.subtype (rU.rep l) =
      (gU l)⁻¹ * placeFactorPoint u.1 a * gU l),
    IsStableFibreMatching (placeFactorTwist_involutive D u.1) (placeFactorTwist_point D ha u.1)
      (commute_placeFactorPoint D hreg q u) IsEmbedding.subtypeVal
      (exists_placeFactorUnitary_eq D u.1) (placeFactorTwist_unitary D u.1) hy₀ rD rU gU hgU
      mG mG' φ f

set_option maxHeartbeats 400000 in
/-- **Stable matching at a prime from the places of `E` above it.** Let `σ` enumerate the places
of `E` above the prime `q`. If, at each place `σ i`, the functions `φ i` and `f i` match stably
for right-invariant Haar measures `mG i` and `mG' i`, then the products
`y ↦ Π_i φ i (y_{σ i})` on `G_ℚ(ℚ_q)` and `u ↦ Π_i f i (u_{σ i})` on `G₀(ℚ_q)` match stably for
the product measures carried to `G_ℚ(ℚ_q)` and `G₀(ℚ_q)`, for every point of the fibre and all
representatives. -/
theorem isPlaceStableFibreMatching_of_placesAbove {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (q : FinitePlace ℚ) {m : ℕ}
    (σ : Fin m ≃ FinitePlacesAbove E q)
    (mG : ∀ i, Measure ((σ i).1.adicCompletion E ⊗[E] A)ˣ) [∀ i, (mG i).IsHaarMeasure]
    [∀ i, (mG i).IsMulRightInvariant]
    (mG' : ∀ i, Measure (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary)
    [∀ i, (mG' i).IsHaarMeasure] [∀ i, (mG' i).IsMulRightInvariant]
    (φ : ∀ i, ((σ i).1.adicCompletion E ⊗[E] A)ˣ → ℂ)
    (f : ∀ i, (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary → ℂ)
    (h : ∀ i, IsPlaceFactorStableMatching D ha hreg q (σ i) (mG i) (mG' i) (φ i) (f i))
    {y₀ : PlaceGroupPoints ℚ GQ (.inr q)} (hy₀ : y₀ ∈ placeTwistedFibre D a (.inr q))
    (rD : ConjugacyRepresentatives (divisionRationalLocalTwist D (.inr q))
      (placeTwistedFibre D a (.inr q)))
    (rU : ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ (.inr q)))
      (placeUnitaryStableSet D a (.inr q)))
    (gU : Fin rU.count → PlaceGroupPoints ℚ GQ (.inr q))
    (hgU : ∀ l, (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ (.inr q))
      (rU.rep l : PlaceGroupPoints ℚ G₀ (.inr q)) =
        (gU l)⁻¹ * divisionRationalLocalPoint D (.inr q) a * gU l) :
    IsPlaceStableFibreMatching D ha hreg (.inr q) hy₀ rD rU gU hgU
      (Measure.map (placeFactorsFinEquiv D q σ).symm (Measure.pi mG))
      (Measure.map (placeFactorsUnitaryEquiv D q σ).symm (Measure.pi mG'))
      (fun y => ∏ i, φ i (placeFactorsFinEquiv D q σ y i))
      (fun u => ∏ i, f i (placeFactorsUnitaryEquiv D q σ u i)) := by
  classical
  let eF := placeFactorsFinEquiv D q σ
  let eU := placeFactorsUnitaryEquiv D q σ
  let θ : ∀ i, ((σ i).1.adicCompletion E ⊗[E] A)ˣ →* ((σ i).1.adicCompletion E ⊗[E] A)ˣ :=
    fun i => placeFactorTwist D (σ i).1
  let P : ∀ i, ((σ i).1.adicCompletion E ⊗[E] A)ˣ := fun i => placeFactorPoint (σ i).1 a
  let j : ∀ i, (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary →*
      ((σ i).1.adicCompletion E ⊗[E] A)ˣ :=
    fun i => (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary.subtype
  let θ₂ := divisionRationalLocalTwist D (.inr q)
  let j₂ := (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ (.inr q))
  -- compatibilities of the decompositions
  have hθF : ∀ y, eF (θ₂ y) = piTwist θ (eF y) := placeFactorsFinEquiv_twist D q σ
  have hPF : eF (divisionRationalLocalPoint D (.inr q) a) = P := placeFactorsFinEquiv_point D q σ a
  have hjF : ∀ w, eF (j₂ w) = piMapHom j (eU w) := fun w =>
    funext fun i => (placeFactorsUnitaryEquiv_apply D q σ w i).symm
  -- topology of the factors
  have _ : T2Space (∀ i, ((σ i).1.adicCompletion E ⊗[E] A)ˣ) :=
    eF.symm.toHomeomorph.isEmbedding.t2Space
  have _ : SecondCountableTopology (∀ i, ((σ i).1.adicCompletion E ⊗[E] A)ˣ) :=
    eF.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have _ : LocallyCompactSpace (∀ i, ((σ i).1.adicCompletion E ⊗[E] A)ˣ) :=
    eF.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have _ : ∀ i, T2Space ((σ i).1.adicCompletion E ⊗[E] A)ˣ := t2Space_factor
  have _ : ∀ i, SecondCountableTopology ((σ i).1.adicCompletion E ⊗[E] A)ˣ :=
    secondCountableTopology_factor
  have _ : ∀ i, LocallyCompactSpace ((σ i).1.adicCompletion E ⊗[E] A)ˣ :=
    locallyCompactSpace_factor
  have hθc₂ : Continuous θ₂ := continuous_divisionRationalLocalTwist D _
  have hθc : ∀ i, Continuous (θ i) := by
    refine continuous_of_continuous_piTwist ?_
    have hT : (piTwist θ : (∀ i, ((σ i).1.adicCompletion E ⊗[E] A)ˣ) → _) =
        fun x => eF (θ₂ (eF.symm x)) :=
      funext fun x => by rw [hθF, eF.apply_symm_apply]
    rw [hT]
    exact eF.continuous.comp (hθc₂.comp eF.symm.continuous)
  have _ : ∀ i, LocallyCompactSpace (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary :=
    fun i => (show IsClosed ((D.involution.baseChange ((σ i).1.adicCompletion E)).unitary :
        Set ((σ i).1.adicCompletion E ⊗[E] A)ˣ) from
      isClosed_eq continuous_id (hθc i)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : ∀ i, T2Space (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary :=
    fun _ => IsEmbedding.subtypeVal.t2Space
  have _ : ∀ i, SecondCountableTopology
      (D.involution.baseChange ((σ i).1.adicCompletion E)).unitary :=
    fun _ => IsEmbedding.subtypeVal.secondCountableTopology
  -- the point of the product fibre and product representatives
  have hy₀F : eF y₀ ∈ twistedNormFibre (piTwist θ) P :=
    (mem_twistedNormFibre_map_iff eF.toMulEquiv hθF hPF y₀).1 hy₀
  have hy₀i := (mem_twistedNormFibre_piTwist θ P (eF y₀)).1 hy₀F
  let rDF := mapFibreRepresentatives eF.toMulEquiv hθF hPF rD
  let rUF := mapStableRepresentatives eF.toMulEquiv eU.toMulEquiv hjF hPF rU
  obtain ⟨w₀, hw₀⟩ := pi_range_of_range (θ := θ) (j := j)
    (fun i => exists_placeFactorUnitary_eq D (σ i).1) P
    (piTwist_fix fun i => placeFactorTwist_point D ha (σ i).1)
  have hw₀S : w₀ ∈ conjugateStableSet (piMapHom j) P := ⟨1, by rw [hw₀]; group⟩
  let rDi : ∀ i, ConjugacyRepresentatives (θ i) (twistedNormFibre (θ i) (P i)) := fun i =>
    (nonempty_factorRepresentatives (Θ := piTwist θ) (fun _ _ => rfl)
      (mem_twistedNormFibre_piTwist θ P) hy₀F rDF i).some
  let rUi : ∀ i, ConjugacyRepresentatives (MonoidHom.id _) (conjugateStableSet (j i) (P i)) :=
    fun i => (nonempty_factorRepresentatives (Θ := MonoidHom.id _)
      (θ := fun i => MonoidHom.id _) (fun _ _ => rfl)
      (mem_conjugateStableSet_piMapHom j P) hw₀S rUF i).some
  choose gUi hgUi using fun i (l : Fin (rUi i).count) => ((rUi i).rep l).2
  -- the product matching and its transport
  have hG2 := isStableFibreMatching_pi (θ := θ) (p := P) (j := j) hθc
    (fun i => placeFactorTwist_involutive D (σ i).1)
    (fun i => placeFactorTwist_point D ha (σ i).1)
    (fun i => commute_placeFactorPoint D hreg q (σ i)) (fun _ => IsEmbedding.subtypeVal)
    (fun i => exists_placeFactorUnitary_eq D (σ i).1)
    (fun i => placeFactorTwist_unitary D (σ i).1) hy₀i rDi rUi gUi hgUi mG mG' φ f
    (fun i => h i (hy₀i i) (rDi i) (rUi i) (gUi i) (hgUi i))
  have hφ : ((fun y => ∏ i, φ i (eF y i)) ∘ eF.symm) = fun x => ∏ i, φ i (x i) :=
    funext fun x => by simp only [Function.comp_apply, eF.apply_symm_apply]
  have hf : ((fun w => ∏ i, f i (eU w i)) ∘ eU.symm) = fun x => ∏ i, f i (x i) :=
    funext fun x => by simp only [Function.comp_apply, eU.apply_symm_apply]
  rw [← hφ, ← hf] at hG2
  have hθe : ∀ x, eF.symm (piTwist θ x) = θ₂ (eF.symm x) := fun x => by
    apply eF.injective
    rw [hθF, eF.apply_symm_apply, eF.apply_symm_apply]
  have hpe : eF.symm P = divisionRationalLocalPoint D (.inr q) a := by
    rw [← hPF, eF.symm_apply_apply]
  have hje : ∀ w, eF.symm (piMapHom j w) = j₂ (eU.symm w) := fun w => by
    apply eF.injective
    rw [hjF, eF.apply_symm_apply, eU.apply_symm_apply]
  exact (isPlaceStableFibreMatching_iff D ha hreg (.inr q) hy₀ rD rU gU hgU _ _ _ _).2
    (hG2.of_equiv hθc₂ eF.symm eU.symm hθe hpe hje (divisionRationalLocalTwist_twist D _)
      (divisionRationalLocalTwist_localPoint D ha _)
      (commute_of_commute_divisionRationalLocalPoint D hreg _)
      ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ (.inr q))
        (unitaryDivisionInclusion D)).isEmbedding
      (exists_unitaryDivisionInclusion_eq_of_twist D _)
      (divisionRationalLocalTwist_unitaryDivisionInclusion D _) hy₀ rD rU gU hgU)

end PlaceFactors

end Langlands.Shimura.HarrisClozel
