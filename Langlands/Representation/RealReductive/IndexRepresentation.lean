import Langlands.Representation.RealReductive.IndexDensity
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.AdmissibleCenterFinite

/-!
# The representations `Λ^q 𝔭⁻ ⊗ E` behind the index density

For a Hermitian grading `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻` of a pair `(𝔤, K)` and a representation
`σ_K` of `K` on `E`, this file packages `Ad(k)|_{𝔭⁻}` as a representation of `K`
(`HermitianGrading.minusAdRep`) and defines the representations
`τ_q(k) = Λ^q Ad(k)|_{𝔭⁻} ⊗ σ_K(k)` on `Λ^q 𝔭⁻ ⊗ E` (`HermitianGrading.indexRep`).

For a linear real reductive group `R` with maximal compact subgroup `K`:

* the index density on `K` is `φ_E(k) = ∑_q (−1)^q tr τ_q(k⁻¹)` (`indexDensity_coe`);
* the coefficients `k ↦ ℓ(Ad(k) Y)` of `Ad|_{𝔭⁻}` are continuous
  (`continuous_minusAd_coefficient`), and so are those of every `τ_q` when the coefficients of
  `σ_K` are (`continuous_indexRep_coefficient`);
* a family of endomorphisms of a finite-dimensional space with continuous coefficients has
  continuous trace and continuous matrices (`continuous_trace_of_coefficient`,
  `continuous_toMatrix_of_coefficient`).
-/

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.HermitianGrading

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (Hg : HermitianGrading P)

theorem minusAd_mul (k k' : K) : Hg.minusAd (k * k') = Hg.minusAd k * Hg.minusAd k' := by
  refine LinearMap.ext fun Y => Subtype.ext ?_
  simp [coe_minusAd_apply, map_mul, Module.End.mul_apply]

theorem minusAd_one : Hg.minusAd 1 = 1 := by
  refine LinearMap.ext fun Y => Subtype.ext ?_
  simp [coe_minusAd_apply]

/-- `Ad(k)|_{𝔭⁻}` as a representation of `K` on `𝔭⁻`. -/
def minusAdRep : Representation ℂ K Hg.minus where
  toFun := Hg.minusAd
  map_one' := Hg.minusAd_one
  map_mul' := Hg.minusAd_mul

@[simp] theorem minusAdRep_apply (k : K) : Hg.minusAdRep k = Hg.minusAd k := rfl

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **The representation `τ_q = Λ^q 𝔭⁻ ⊗ E`** of `K`:
`τ_q(k) = Λ^q Ad(k)|_{𝔭⁻} ⊗ σ_K(k)`. -/
def indexRep (σK : Representation ℂ K E) (q : ℕ) :
    Representation ℂ K (⋀[ℂ]^q Hg.minus ⊗[ℂ] E) where
  toFun k := TensorProduct.map (exteriorPower.map q (Hg.minusAd k)) (σK k)
  map_one' := by
    rw [minusAd_one, map_one]
    change TensorProduct.map (exteriorPower.map q LinearMap.id) LinearMap.id = LinearMap.id
    rw [exteriorPower.map_id, TensorProduct.map_id]
  map_mul' k k' := by
    rw [minusAd_mul, map_mul, ← TensorProduct.map_mul]
    congr 1
    exact exteriorPower.map_comp (Hg.minusAd k') (Hg.minusAd k)

theorem indexRep_apply (σK : Representation ℂ K E) (q : ℕ) (k : K) :
    Hg.indexRep σK q k = TensorProduct.map (exteriorPower.map q (Hg.minusAd k)) (σK k) := rfl

end Langlands.Archimedean.HermitianGrading

namespace Langlands.RealReductive

section Coefficients

variable {X : Type*} [TopologicalSpace X] {M : Type*} [AddCommGroup M] [Module ℂ M]
  [FiniteDimensional ℂ M]

/-- A family of endomorphisms of a finite-dimensional space whose coefficients
`x ↦ ℓ(A(x) v)` are continuous has continuous trace. -/
theorem continuous_trace_of_coefficient (A : X → Module.End ℂ M)
    (hA : ∀ (v : M) (ℓ : M →ₗ[ℂ] ℂ), Continuous fun x => ℓ (A x v)) :
    Continuous fun x => LinearMap.trace ℂ M (A x) := by
  let b := Module.finBasis ℂ M
  have h : ∀ x, LinearMap.trace ℂ M (A x) = ∑ i, b.coord i (A x (b i)) := fun x => by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ => hA (b i) (b.coord i)

omit [FiniteDimensional ℂ M] in
/-- A family of endomorphisms of a finite-dimensional space whose coefficients are continuous
has continuous matrices in every finite basis. -/
theorem continuous_toMatrix_of_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ M) (A : X → Module.End ℂ M)
    (hA : ∀ (v : M) (ℓ : M →ₗ[ℂ] ℂ), Continuous fun x => ℓ (A x v)) :
    Continuous fun x => LinearMap.toMatrix b b (A x) :=
  continuous_pi fun i => continuous_pi fun j => by
    simpa [LinearMap.toMatrix_apply, Module.Basis.coord_apply] using hA (b j) (b.coord i)

/-- Coefficients of a family of maps `X → (M → N)` given by expanding in bases. Over a pure
tensor `ιMulti Y ⊗ e`, a coefficient of `Λ^q A(x) ⊗ B(x)` is a polynomial in the coefficients
of `A(x)` and `B(x)`. -/
theorem continuous_tensor_exteriorPower_coefficient {N : Type*} [AddCommGroup N] [Module ℂ N]
    [FiniteDimensional ℂ N] {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (q : ℕ) (A : X → Module.End ℂ N) (B : X → Module.End ℂ E)
    (hA : ∀ (v : N) (ℓ : N →ₗ[ℂ] ℂ), Continuous fun x => ℓ (A x v))
    (hB : ∀ (v : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun x => ℓ (B x v))
    (w : ⋀[ℂ]^q N ⊗[ℂ] E) (ℓ : (⋀[ℂ]^q N ⊗[ℂ] E) →ₗ[ℂ] ℂ) :
    Continuous fun x => ℓ (TensorProduct.map (exteriorPower.map q (A x)) (B x) w) := by
  induction w using TensorProduct.inductionOn with
  | add w z hw hz =>
    simp only [map_add]
    exact hw.add hz
  | tmul u e =>
    have hu : u ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ q)) := by
      rw [exteriorPower.ιMulti_span]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨y, rfl⟩ := hu
      let b := Module.finBasis ℂ N
      let c := Module.finBasis ℂ E
      -- `Φ m` is the multilinear map `Y ↦ ℓ (ιMulti Y ⊗ c m)`.
      let Φ : Fin (Module.finrank ℂ E) → MultilinearMap ℂ (fun _ : Fin q => N) ℂ := fun m =>
        ((ℓ.comp ((TensorProduct.mk ℂ (⋀[ℂ]^q N) E).flip (c m))).compAlternatingMap
          (exteriorPower.ιMulti ℂ q)).toMultilinearMap
      have hexpand (a : Fin q → N) (e' : E) :
          ℓ (exteriorPower.ιMulti ℂ q a ⊗ₜ[ℂ] e') =
            ∑ m, c.coord m e' * ∑ j : Fin q → Fin (Module.finrank ℂ N),
              (∏ i, b.coord (j i) (a i)) * Φ m (fun i => b (j i)) := by
        conv_lhs => rw [← c.sum_repr e']
        rw [TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply]
        congr 1
        calc ℓ (exteriorPower.ιMulti ℂ q a ⊗ₜ[ℂ] c m) = Φ m a := rfl
          _ = Φ m (fun i => ∑ j, b.coord j (a i) • b j) :=
            congrArg (Φ m) (funext fun i => (b.sum_repr (a i)).symm)
          _ = _ := by
            rw [(Φ m).map_sum]
            simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
      have heq (x : X) : ℓ (TensorProduct.map (exteriorPower.map q (A x)) (B x)
          (exteriorPower.ιMulti ℂ q y ⊗ₜ[ℂ] e)) =
          ℓ (exteriorPower.ιMulti ℂ q (fun i => A x (y i)) ⊗ₜ[ℂ] B x e) := by
        rw [TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti]
        rfl
      rw [show (fun x => ℓ (TensorProduct.map (exteriorPower.map q (A x)) (B x)
          (exteriorPower.ιMulti ℂ q y ⊗ₜ[ℂ] e))) = fun x => ∑ m, c.coord m (B x e) *
            ∑ j : Fin q → Fin (Module.finrank ℂ N),
              (∏ i, b.coord (j i) (A x (y i))) * Φ m (fun i => b (j i)) from
          funext fun x => (heq x).trans (hexpand _ _)]
      exact continuous_finsetSum _ fun m _ => (hB e (c.coord m)).mul
        (continuous_finsetSum _ fun j _ =>
          (continuous_finsetProd _ fun i _ => hA (y i) (b.coord (j i))).mul continuous_const)
    | zero =>
      simpa only [TensorProduct.zero_tmul, map_zero] using
        (continuous_const : Continuous fun _ : X => (0 : ℂ))
    | add u z _ _ hu hz =>
      simp only [TensorProduct.add_tmul, map_add]
      exact hu.add hz
    | smul a u _ hu =>
      simp only [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
      exact continuous_const.mul hu

end Coefficients

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (Hg : HermitianGrading R.harishChandraPair)

/-- The index density on `K` is `φ_E(k) = ∑_q (−1)^q tr τ_q(k⁻¹)`. -/
theorem indexDensity_coe {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σK : Representation ℂ R.maximalCompact E) (k : R.maximalCompact) :
    R.indexDensity Hg σK (k : G) =
      ∑ q ∈ Finset.range (Module.finrank ℂ Hg.minus + 1),
        (-1 : ℂ) ^ q * LinearMap.trace ℂ _ (Hg.indexRep σK q k⁻¹) := by
  simp only [RealReductiveGroup.indexDensity, dite_eq_left k.2]
  rfl

/-- The coefficients `k ↦ ℓ(Ad(k) Y)` of `Ad|_{𝔭⁻}` are continuous on `K`. -/
theorem continuous_minusAd_coefficient (Y : Hg.minus) (ℓ : Hg.minus →ₗ[ℂ] ℂ) :
    Continuous fun k : R.maximalCompact => ℓ (Hg.minusAd k Y) := by
  obtain ⟨g, hg⟩ := Hg.minus.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have h : ∀ k : R.maximalCompact,
      ℓ (Hg.minusAd k Y) = (ℓ ∘ₗ g) (R.complexAdjoint (k : G) (Y : R.complexLieAlgebra)) := by
    intro k
    rw [← Langlands.RealReductive.pairAdjoint_eq_complexAdjoint R]
    change ℓ (Hg.minusAd k Y) = ℓ (g ((Hg.minusAd k Y : Hg.minus) : R.complexLieAlgebra))
    change _ = ℓ ((g ∘ₗ Hg.minus.subtype) (Hg.minusAd k Y))
    rw [hg, LinearMap.id_apply]
  simp_rw [h]
  exact (R.continuous_apply_complexAdjoint (ℓ ∘ₗ g) Y).comp continuous_subtype_val

/-- The coefficients of `τ_q = Λ^q 𝔭⁻ ⊗ E` are continuous on `K` when those of `σ_K` are. -/
theorem continuous_indexRep_coefficient {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (σK : Representation ℂ R.maximalCompact E)
    (hσ : ∀ (e : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k : R.maximalCompact => ℓ (σK k e))
    (q : ℕ) (w : ⋀[ℂ]^q Hg.minus ⊗[ℂ] E) (ℓ : (⋀[ℂ]^q Hg.minus ⊗[ℂ] E) →ₗ[ℂ] ℂ) :
    Continuous fun k : R.maximalCompact => ℓ (Hg.indexRep σK q k w) :=
  continuous_tensor_exteriorPower_coefficient q (fun k => Hg.minusAd k) (fun k => σK k)
    (fun Y ℓ => continuous_minusAd_coefficient R Hg Y ℓ) hσ w ℓ

end Langlands.RealReductive
