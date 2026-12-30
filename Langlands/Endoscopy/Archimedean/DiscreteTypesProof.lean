import Langlands.Endoscopy.Archimedean.DiscreteCompactProof
import Langlands.Endoscopy.Archimedean.DiscreteTypes
import Langlands.Representation.RealReductive.CompactCartanProjectedHeight
import Langlands.Representation.RealReductive.CompactKTypeCartanWeight
import Langlands.Representation.RealReductive.DiscreteSeriesInfinitesimalCharacterReductionProof
import Langlands.Representation.RealReductive.ZeroReductiveInnerType
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth

noncomputable section

open MeasureTheory Langlands.RealReductive Langlands.Archimedean
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

namespace DiscreteTypes

section Characters

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

private def character (ν : H →ₗ[ℝ] ℂ) : Multiplicative H →* ℂ where
  toFun X := Complex.exp (ν X.toAdd)
  map_one' := by simp
  map_mul' X Y := by simp [Complex.exp_add]

private theorem character_injective : Function.Injective (character (H := H)) := by
  intro ν ν' he
  apply LinearMap.ext
  intro X
  have hd (z : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z)) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z).cexp
  have hfun : (fun t : ℝ => Complex.exp ((t : ℂ) * ν X)) =
      fun t : ℝ => Complex.exp ((t : ℂ) * ν' X) := by
    funext t
    simpa [character, Complex.real_smul] using DFunLike.congr_fun he (Multiplicative.ofAdd (t • X))
  exact (hd _).unique (hfun.symm ▸ hd (ν' X))

/-- Restricting the linear functionals on a finite-dimensional space along a map
from a real vector space yields only finitely many exponential characters. -/
theorem finite_exponential_coefficients {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : H → V) :
    {ν : H →ₗ[ℝ] ℂ | ∃ ℓ : V →ₗ[ℂ] ℂ, ∀ X, ℓ (A X) = Complex.exp (ν X)}.Finite := by
  let F := {ν : H →ₗ[ℝ] ℂ | ∃ ℓ : V →ₗ[ℂ] ℂ, ∀ X, ℓ (A X) = Complex.exp (ν X)}
  have hex : ∀ ν : F, ∃ ℓ : V →ₗ[ℂ] ℂ, ∀ X, ℓ (A X) = Complex.exp (ν.val X) :=
    fun ν => ν.property
  choose ℓ hℓ using hex
  let L : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (Multiplicative H → ℂ) := {
    toFun f X := f (A X.toAdd)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : LinearIndependent ℂ ℓ := by
    apply LinearIndependent.of_comp L
    have h : L ∘ ℓ = fun ν : F => (character ν.val : Multiplicative H → ℂ) :=
      funext fun ν => funext fun X => hℓ ν X.toAdd
    rw [h]
    exact (linearIndependent_monoidHom (Multiplicative H) ℂ).comp _
      (character_injective.comp Subtype.val_injective)
  exact hi.finite

end Characters

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (S : RealReductiveGroup 𝔸 G) {𝔱 : LieSubalgebra ℝ S.lieAlgebra}
  {d : ℕ} (τ : S.maximalCompact →* Matrix (Fin d) (Fin d) ℂ)

private def expK (ht : S.IsCompactCartan 𝔱) (X : 𝔱) : S.maximalCompact :=
  ⟨S.exp X, S.exp_mem_maximalCompact (ht.2 X.property)⟩

private theorem lift (π : HilbertRepresentation.{v,w} G)
    (hadm : IsAdmissibleLC π.toFrechet.action S.maximalCompact)
    (ρ : Representation ℂ S.maximalCompact (harishChandraSpace S π.toFrechet))
    (hρ : ∀ (k : S.maximalCompact) (x : harishChandraSpace S π.toFrechet),
      (ρ k x).val = π.action (k : G) x.val)
    (hn : intertwiners π.action S.maximalCompact d τ ≠ ⊥) :
    ∃ T : (Fin d → ℂ) →ₗ[ℂ] harishChandraSpace S π.toFrechet,
      T ≠ 0 ∧ ∀ k x, T (τ k *ᵥ x) = ρ k (T x) := by
  obtain ⟨T, hT, hT0⟩ := (Submodule.ne_bot_iff _).mp hn
  have hf (x : Fin d → ℂ) : T x ∈ harishChandraSpace S π.toFrechet := by
    rw [harishChandraSpace_eq_kFiniteVectors S π.toFrechet hadm]
    let σ := π.toFrechet.linearRepresentation.comp S.maximalCompact.subtype
    let U : Subrepresentation σ := ⟨LinearMap.range T, fun k _ hy => by
      obtain ⟨y, rfl⟩ := hy
      exact ⟨_, hT k y⟩⟩
    have : FiniteDimensional ℂ U.toSubmodule := inferInstanceAs (FiniteDimensional ℂ (LinearMap.range T))
    exact Langlands.FiniteVectors.isFiniteVector_of_mem σ U (show T x ∈ U from ⟨x, rfl⟩)
  let P : (Fin d → ℂ) →ₗ[ℂ] harishChandraSpace S π.toFrechet :=
    T.codRestrict (harishChandraSpace S π.toFrechet) hf
  refine ⟨P, fun h => hT0 ?_, fun k x => Subtype.ext ?_⟩
  · apply LinearMap.ext
    intro x
    have hx : P x = 0 := by rw [h, LinearMap.zero_apply]
    exact congrArg (fun z : harishChandraSpace S π.toFrechet => z.val) hx
  · exact (hT k x).trans (hρ k (P x)).symm

set_option maxHeartbeats 800000 in
private theorem highest [ConnectedSpace G] (ht : S.IsCompactCartan 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hd : S.IsPositiveSystem 𝔱 Δ) (M : GKModule.{u,v,w} S)
    (T : (Fin d → ℂ) →ₗ[ℂ] M.Space) (hn : T ≠ 0)
    (hi : ∀ k x, T (τ k *ᵥ x) = M.compactAction k (T x)) :
    ∃ ν : 𝔱 →ₗ[ℝ] ℂ, (∃ ℓ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ,
      ∀ X, ℓ (τ (expK S ht X)) = Complex.exp (ν X)) ∧
      S.compactCartanHighestWeightSpace (S.compactPositiveRoots Δ) M.lieAction ν ≠ ⊥ := by
  obtain ⟨X₀, _, he⟩ := hd
  have hp : ∀ α ∈ Δ, 0 < (α X₀).im := fun α hα => (he ▸ hα).2
  have hs : ∀ k, ∀ y ∈ LinearMap.range T, M.compactAction k y ∈ LinearMap.range T := by
    rintro k _ ⟨x, rfl⟩
    exact ⟨_, hi k x⟩
  obtain ⟨ν, y, ⟨x, rfl⟩, hnz, hw⟩ := S.exists_compactHighest_in_subspace (X := M)
    ht hp (LinearMap.range T) hs (mt LinearMap.range_eq_bot.mp hn)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hnz
  refine ⟨ν, ⟨ℓ.comp (T.comp ((Matrix.mulVecBilin ℂ ℂ).flip x)), ?_⟩,
    (Submodule.ne_bot_iff _).mpr ⟨_, hw, hnz⟩⟩
  have hδ : S.IsKTypeDifferential M.compactAction (M.lieAction.comp S.kAlgebra.incl) :=
    ⟨M.compatible.2.1, fun γ Z => M.compatible.2.2.1 γ Z⟩
  have hx : T x ∈ S.compactCartanKWeightSpace ht (M.lieAction.comp S.kAlgebra.incl) ν :=
    (S.mem_compactCartanKWeightSpace ht).mpr (S.mem_compactCartanWeightSpace.mp hw.1)
  intro X
  change ℓ (T (τ (expK S ht X) *ᵥ x)) = _
  rw [hi, hδ.exp_apply_of_mem_weight ht hx X _ rfl, map_smul, hℓ, smul_eq_mul, mul_one]

end DiscreteTypes

open DiscreteTypes

set_option maxHeartbeats 1600000 in
theorem discreteTypes : DiscreteTypesStatement.{u,v,w} := by
  classical
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR hconn S _ _ μ hμ 𝔱 ht d τ detected
  have hp := discreteSeriesParametrization.{u,v,w} R hR hconn μ hμ 𝔱 ht
  have hf := finite_exponential_coefficients (fun X => τ (expK S ht X))
  have hc := (discreteCompact.{u,v,w} R hR hconn μ hμ 𝔱 ht _ hf).1
  let Λ := {lam | ∃ π, S.IsDiscreteSeriesOfParameter 𝔱 lam μ π ∧ detected π}
  have hΛ : Λ.Finite := by
    refine hc.subset ?_
    rintro lam ⟨π, hπ, hdet⟩
    obtain ⟨ρ, δ, _, hHC, _⟩ := hp.2.2.2.1 lam π hπ
    have hadm := isAdmissibleLC_of_isUnitaryOnZeroGroup S (R.zeroReductive_isInnerType hR)
      π hπ.2.2.2.2.1 hπ.2.2.2.2.2.1.1 1 (by
        intro a x
        have ha : (a : R.zeroGroup) = 1 := Subgroup.mem_bot.mp
          (show (a : R.zeroGroup) ∈ (⊥ : Subgroup R.zeroGroup) by
            rw [← R.zeroReductive_splitComponent hR]; exact a.property)
        simp [ha])
    obtain ⟨T, hn, hi⟩ := DiscreteTypes.lift S τ π hadm ρ hHC.1 hdet
    let M : GKModule.{u,v,w} S := {
      Space := harishChandraSpace S π.toFrechet
      compactAction := ρ
      lieAction := δ
      compatible := hHC.2.2 }
    have hd := (compactCartanCharacterData S 𝔱 ht).2.2.2.1 lam hπ.2.2.1
    exact ⟨π, hπ, ρ, δ, hHC, highest S τ ht hd M T hn hi⟩
  let _ := hΛ.fintype
  have hex : ∀ lam : Λ, ∃ π, S.IsDiscreteSeriesOfParameter 𝔱 lam.val μ π ∧ detected π :=
    fun lam => lam.property
  choose rep hrep using hex
  refine ⟨hΛ, Set.range rep, Set.finite_range rep, ?_, ?_⟩
  · rintro _ ⟨lam, rfl⟩
    exact ⟨(hrep lam).1.2.2.2.2.1, (hrep lam).1.2.2.2.2.2.1, (hrep lam).2⟩
  intro π hirr hd htau
  obtain ⟨lam, _, hπ⟩ := hp.1 π hirr hd
  let a : Λ := ⟨lam, π, hπ, htau⟩
  have he := hp.2.2.1
  exact ⟨rep a, Set.mem_range_self a, (he lam lam π (rep a) hπ (hrep a).1).mpr
    ((he lam lam π π hπ hπ).mp ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩)⟩

end Langlands.Endoscopy.Archimedean
