import Langlands.Representation.Archimedean.GKModulePi
import Langlands.Representation.RealReductive.KTypeMultiplicityStatement
import Langlands.Representation.RealReductive.CharacterExpansionData
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.KFiniteLaplacian
import Langlands.Representation.RealReductive.Bridge.HarishChandraOrthogonalSum

/-! # Multiplicities of compact types along equivalences and finite products -/

noncomputable section

set_option autoImplicit false

open scoped Matrix

namespace Langlands.Archimedean

section Intertwiners

variable {K : Type*} [Group K] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

/-- A linear equivalence commuting with `K` identifies the spaces of `K`-intertwiners from a
matrix representation `τ`, by composition. -/
def gkIntertwinersCongr {ρ : Representation ℂ K V} {ρ' : Representation ℂ K W} (e : V ≃ₗ[ℂ] W)
    (he : ∀ (k : K) (x : V), e (ρ k x) = ρ' k (e x)) (d : ℕ)
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    gkIntertwiners ρ d τ ≃ₗ[ℂ] gkIntertwiners ρ' d τ where
  toFun T := ⟨e.toLinearMap ∘ₗ T.1, fun k x => by
    change e (T.1 (τ k *ᵥ x)) = ρ' k (e (T.1 x))
    rw [T.2 k x, he]⟩
  invFun T := ⟨e.symm.toLinearMap ∘ₗ T.1, fun k x => by
    change e.symm (T.1 (τ k *ᵥ x)) = ρ k (e.symm (T.1 x))
    rw [T.2 k x]
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => map_add e _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => map_smul e _ _)
  left_inv T := Subtype.ext (LinearMap.ext fun x => e.symm_apply_apply (T.1 x))
  right_inv T := Subtype.ext (LinearMap.ext fun x => e.apply_symm_apply (T.1 x))

theorem finrank_gkIntertwiners_congr {ρ : Representation ℂ K V} {ρ' : Representation ℂ K W}
    (e : V ≃ₗ[ℂ] W) (he : ∀ (k : K) (x : V), e (ρ k x) = ρ' k (e x)) (d : ℕ)
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    Module.finrank ℂ (gkIntertwiners ρ d τ) = Module.finrank ℂ (gkIntertwiners ρ' d τ) :=
  (gkIntertwinersCongr e he d τ).finrank_eq

end Intertwiners

section Pi

variable {K : Type*} [Group K] {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)]

/-- The `K`-intertwiners from `τ` into a product are the families of `K`-intertwiners into the
factors. -/
def gkIntertwinersPiEquiv (ρ : ∀ i, Representation ℂ K (V i)) (d : ℕ)
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    gkIntertwiners (HarishChandraPair.piRepresentation ρ) d τ ≃ₗ[ℂ]
      ∀ i, gkIntertwiners (ρ i) d τ where
  toFun T i := ⟨LinearMap.proj i ∘ₗ T.1, fun k x => congrFun (T.2 k x) i⟩
  invFun S := ⟨LinearMap.pi fun i => (S i).1, fun k x => funext fun i => (S i).2 k x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  right_inv _ := rfl

/-- The multiplicity of `τ` in a finite product is the sum of its multiplicities in the
factors. -/
theorem finrank_gkIntertwiners_pi [Fintype ι] (ρ : ∀ i, Representation ℂ K (V i)) (d : ℕ)
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) (h : ∀ i, FiniteDimensional ℂ (gkIntertwiners (ρ i) d τ)) :
    Module.finrank ℂ (gkIntertwiners (HarishChandraPair.piRepresentation ρ) d τ) =
      ∑ i, Module.finrank ℂ (gkIntertwiners (ρ i) d τ) := by
  rw [(gkIntertwinersPiEquiv ρ d τ).finrank_eq, Module.finrank_pi_fintype]

/-- A finite product of admissible representations of `K` is admissible. -/
theorem isAdmissibleGKModule_pi [TopologicalSpace K] [Finite ι]
    {ρ : ∀ i, Representation ℂ K (V i)} (h : ∀ i, IsAdmissibleGKModule (ρ i)) :
    IsAdmissibleGKModule (HarishChandraPair.piRepresentation ρ) := by
  intro d τ hτ
  have := fun i => h i d τ hτ
  exact Module.Finite.equiv (gkIntertwinersPiEquiv ρ d τ).symm

end Pi

end Langlands.Archimedean

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule

/-- The product of a finite family of `(𝔤_ℂ, K)`-modules, with the componentwise actions. -/
def pi {ι : Type} [Finite ι] (X : ι → GKModule.{u, v, w} R) : GKModule.{u, v, w} R where
  Space := ∀ i, (X i).Space
  compactAction := HarishChandraPair.piRepresentation fun i => (X i).compactAction
  lieAction := HarishChandraPair.piLieAction fun i => (X i).lieAction
  compatible := HarishChandraPair.IsGKModule.pi R.harishChandraPair fun i => (X i).compatible

theorem isAdmissible_pi {ι : Type} [Finite ι] (X : ι → GKModule.{u, v, w} R)
    (h : ∀ i, (X i).IsAdmissible) : (pi X).IsAdmissible :=
  isAdmissibleGKModule_pi h

end GKModule

/-- **Compact equivalence from equal multiplicities**, given the multiplicity statement: two
finite families of admissible `(𝔤_ℂ, K)`-modules whose products have the same multiplicity of
every irreducible continuous finite-dimensional representation of `K` have `K`-equivalent
products. -/
theorem exists_compactEquiv_pi_of_finrank (hS : KTypeMultiplicityStatement.{u, v, w} R)
    {ι κ : Type} [Fintype ι] [Fintype κ] (X : ι → GKModule.{u, v, w} R)
    (Y : κ → GKModule.{u, v, w} R) (hX : ∀ i, (X i).IsAdmissible)
    (hY : ∀ j, (Y j).IsAdmissible)
    (h : ∀ (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom.comp τ) →
      ∑ i, (Module.finrank ℂ (gkIntertwiners (X i).compactAction d τ) : ℤ) =
        ∑ j, (Module.finrank ℂ (gkIntertwiners (Y j).compactAction d τ) : ℤ)) :
    ∃ e : (∀ i, (X i).Space) ≃ₗ[ℂ] (∀ j, (Y j).Space),
      ∀ (k : R.maximalCompact) (v : ∀ i, (X i).Space),
        e (fun i => (X i).compactAction k (v i)) = fun j => (Y j).compactAction k (e v j) := by
  obtain ⟨-, hiso⟩ := hS
  refine hiso (GKModule.pi X) (GKModule.pi Y) (GKModule.isAdmissible_pi X hX)
    (GKModule.isAdmissible_pi Y hY) fun d τ hτ => ?_
  beta_reduce at hτ ⊢
  have h1 := finrank_gkIntertwiners_pi (fun i => (X i).compactAction) d τ
    fun i => hX i d τ hτ.1
  have h2 := finrank_gkIntertwiners_pi (fun j => (Y j).compactAction) d τ
    fun j => hY j d τ hτ.1
  change (Module.finrank ℂ (gkIntertwiners
      (HarishChandraPair.piRepresentation fun i => (X i).compactAction) d τ) : ℤ) =
    (Module.finrank ℂ (gkIntertwiners
      (HarishChandraPair.piRepresentation fun j => (Y j).compactAction) d τ) : ℤ)
  rw [h1, h2]
  push_cast
  exact h d τ hτ.1 hτ.2

/-- **Multiplicities on the Grothendieck group**, given the multiplicity statement: an identity
`[X] = ∑ j, a j • [Y j]` of finite-length Harish-Chandra modules gives the same identity of the
multiplicities of every irreducible compact type. -/
theorem finrank_gkIntertwiners_eq_sum_of_grothendieck
    (hS : KTypeMultiplicityStatement.{u, v, w} R) {n : ℕ} (a : Fin n → ℤ)
    (X : FiniteLengthHarishChandraModule.{u, v, w} R)
    (Y : Fin n → FiniteLengthHarishChandraModule.{u, v, w} R)
    (hXY : grothendieckGroup.ofObject R X = ∑ j, a j • grothendieckGroup.ofObject R (Y j))
    (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (hirr : Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom.comp τ)) :
    (Module.finrank ℂ (gkIntertwiners X.val.compactAction d τ) : ℤ) =
      ∑ j, a j * (Module.finrank ℂ (gkIntertwiners (Y j).val.compactAction d τ) : ℤ) := by
  obtain ⟨hmult, -⟩ := hS
  obtain ⟨-, -, N, hN⟩ := hmult d τ ⟨hτ, hirr⟩
  have hX := hN X
  beta_reduce at hX
  rw [← hX, hXY, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hY := hN (Y j)
  beta_reduce at hY
  rw [map_zsmul, ← hY, smul_eq_mul]

/-- The multiplicities of a module of an admissible Hilbert representation are those of the
restriction of `π` to its Harish-Chandra space. -/
theorem finrank_gkIntertwiners_of_isOfHilbertRepresentation (X : GKModule.{u, v, w} R)
    {π : HilbertRepresentation.{v, w'} G} (hX : X.IsOfHilbertRepresentation π) (d : ℕ)
    (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ) :
    Module.finrank ℂ (gkIntertwiners X.compactAction d τ) =
      Module.finrank ℂ (gkIntertwiners (harishChandraKAction R π.toFrechet) d τ) := by
  obtain ⟨ρ, dπ, h, e, he, -⟩ := hX
  exact finrank_gkIntertwiners_congr (ρ' := harishChandraKAction R π.toFrechet) e
    (fun k x => (he k x).trans (Subtype.ext (h.1 k (e x)))) d τ

/-- A linear equivalence of admissible Hilbert representations commuting with `K` preserves
the multiplicities of their Harish-Chandra spaces. -/
theorem finrank_gkIntertwiners_eq_of_compact {π₁ : HilbertRepresentation.{v, w} G}
    {π₂ : HilbertRepresentation.{v, w'} G} (T : π₁.Space ≃ₗ[ℂ] π₂.Space)
    (hT : ∀ (k : R.maximalCompact) x, T (π₁.action k x) = π₂.action k (T x))
    (h₁ : IsAdmissibleLC π₁.action R.maximalCompact)
    (h₂ : IsAdmissibleLC π₂.action R.maximalCompact) (d : ℕ)
    (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ) :
    Module.finrank ℂ (gkIntertwiners (harishChandraKAction R π₁.toFrechet) d τ) =
      Module.finrank ℂ (gkIntertwiners (harishChandraKAction R π₂.toFrechet) d τ) :=
  finrank_gkIntertwiners_congr (ρ := harishChandraKAction R π₁.toFrechet)
    (ρ' := harishChandraKAction R π₂.toFrechet) (harishChandraSpaceEquivOfCompact R T hT h₁ h₂)
    (fun k x => Subtype.ext (hT k x.1)) d τ

/-- For a finite orthogonal decomposition of `π` by isometric intertwining embeddings of
admissible representations `τ k`, the multiplicities of the Harish-Chandra space of `π` are
the sums of those of the `τ k`. -/
theorem finrank_gkIntertwiners_orthogonalSum {ι : Type*} [Fintype ι]
    {π : HilbertRepresentation.{v, w} G} {τ' : ι → HilbertRepresentation.{v, w'} G}
    (e : ∀ k, (τ' k).Space →ₗᵢ[ℂ] π.Space)
    (he : ∀ k g x, e k ((τ' k).action g x) = π.action g (e k x))
    (horth : ∀ k k', k ≠ k' → ∀ x y, inner ℂ (e k x) (e k' y) = 0)
    (hspan : (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤)
    (hadm : ∀ k, IsAdmissibleLC (τ' k).action R.maximalCompact) (d : ℕ)
    (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) :
    Module.finrank ℂ (gkIntertwiners (harishChandraKAction R π.toFrechet) d τ) =
      ∑ k, Module.finrank ℂ (gkIntertwiners (harishChandraKAction R (τ' k).toFrechet) d τ) := by
  rw [← finrank_gkIntertwiners_pi _ d τ fun k =>
    finiteDimensional_gkIntertwiners R (τ' k).toFrechet (hadm k) (fun _ _ => rfl) d τ hτ]
  refine (finrank_gkIntertwiners_congr (orthogonalSumHarishChandraEquiv R e he horth hspan)
    (fun k v => Subtype.ext ?_) d τ).symm
  rw [coe_orthogonalSumHarishChandraEquiv_apply, coe_harishChandraKAction,
    coe_orthogonalSumHarishChandraEquiv_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => he i k (v i).1) ?_
  exact (map_sum (π.action k) _ _).symm

end Langlands.RealReductive
