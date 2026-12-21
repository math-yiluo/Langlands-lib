import Langlands.Representation.RealReductive.CayleyCommonParameter
import Langlands.Representation.RealReductive.CompactCartanWeylCharacterCentreProof
import Langlands.Representation.RealReductive.CartanZeroDominantParameter
import Langlands.Representation.RealReductive.CompactCartanDominantParameter

/-! # Central exponentials on limits of discrete series -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Algebra.HarishChandra MeasureTheory
open scoped Classical Langlands.RealReductive TensorProduct ContDiff Manifold
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2500000
open private exp_root_eq_one_of_mem_center from
  Langlands.Representation.RealReductive.CompactCartanWeylCharacterCentreProof

omit [IsTopologicalGroup G] in
/-- A central element with one eigenvector acts by its eigenvalue throughout
an irreducible continuous representation, including a nonunitary finite factor. -/
private theorem central_eigenvector_scalar {π : HilbertRepresentation.{v,w} G} (hi : π.IsIrreducible)
    {g : G} (hg : g ∈ Subgroup.center G) {a : ℂ} {x : π.Space} (hx : x ≠ 0)
    (he : π.action g x = a • x) (y : π.Space) : π.action g y = a • y := by
  let V := (π.action g - a • ContinuousLinearMap.id ℂ π.Space).ker
  have hv (v : π.Space) : v ∈ V ↔ π.action g v = a • v := sub_eq_zero
  have hs (z : G) (v : π.Space) (h : v ∈ V) : π.action z v ∈ V := by
    rw [hv]
    change (π.action g * π.action z) v = _
    rw [← map_mul, ← Subgroup.mem_center_iff.mp hg z, map_mul]
    change π.action z (π.action g v) = _
    rw [(hv v).mp h, map_smul]
  have ht := (hi.2 V (ContinuousLinearMap.isClosed_ker _) hs).resolve_left fun hb =>
    hx ((Submodule.mem_bot ℂ).mp (hb ▸ (hv x).mpr he))
  exact (hv y).mp (ht.symm ▸ Submodule.mem_top)

theorem GKModule.HasCompactScalar.translation {X F : GKModule.{u,v,w} R}
    {c : R.maximalCompact} {a b : ℂ} (hX : X.HasCompactScalar c a) (hF : F.HasCompactScalar c b)
    (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType) :
    (X.translation F χ hR).HasCompactScalar c (a * b) := by
  have h (v : X.Space ⊗[ℂ] F.Space) :
      tensorKRepresentation X.compactAction F.compactAction c v = (a * b) • v := by
    induction v using TensorProduct.inductionOn with
    | tmul x y => rw [tensorKRepresentation_tmul, hX, hF, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, mul_smul]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
  exact fun v => Subtype.ext (h v.val)

namespace RealReductiveGroup
variable {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ} {Δ Γ : Set (t →ₗ[ℝ] ℂ)}
  {δ : HilbertRepresentation.{v,w} G}

/-- The exponential of a difference of positive half sums is trivial at the centre. -/
theorem exp_rho_sub_eq_one_of_central (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hΓ : R.IsPositiveSystem t Γ) (X : t) (hc : R.exp X ∈ Subgroup.center G) :
    Complex.exp ((rho Γ - rho Δ) X) = 1 := by
  obtain ⟨Y,hY,rfl⟩ := hΔ
  obtain ⟨Z,hZ,rfl⟩ := hΓ
  have hP := R.isCartanPositiveSystem_compactCartanPositiveFinset ht hY
  have hQ := R.isCartanPositiveSystem_compactCartanPositiveFinset ht hZ
  rw [← R.coe_compactCartanPositiveFinset ht Y, ← R.coe_compactCartanPositiveFinset ht Z,
    R.rho_coe_finset_eq_rhoFunctional, R.rho_coe_finset_eq_rhoFunctional,
    rhoFunctional_sub_eq_sum_sdiff hP hQ, LinearMap.sum_apply, Complex.exp_sum]
  exact Finset.prod_eq_one fun γ hγ => exp_root_eq_one_of_mem_center ht
    (hQ.isCartanRoot (Finset.mem_sdiff.mp hγ).1) X hc

/-- The action at central exponentials is computed by the shifted parameter
for every choice of positive system on this compact Cartan. -/
def HasCartanCentralAction (R : RealReductiveGroup A G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (lam : t →ₗ[ℝ] ℂ) (δ : HilbertRepresentation.{v,w} G) : Prop :=
  ∀ Γ : Set (t →ₗ[ℝ] ℂ), R.IsPositiveSystem t Γ → ∀ X : t, R.exp X ∈ Subgroup.center G →
    ∀ y : δ.Space, δ.action (R.exp X) y = Complex.exp ((lam - rho Γ) X) • y

theorem IsHilbertBottomFactor.central_exp {F : HilbertRepresentation.{v,w} G}
    (hF : R.IsHilbertBottomFactor Δ lam F) (ht : R.IsCompactCartan t)
    (X : t) (hc : R.exp X ∈ Subgroup.center G) :
    (hilbertGKModule R F).HasCompactScalar ⟨R.exp X, R.exp_mem_maximalCompact (ht.2 X.property)⟩
      (Complex.exp (lam X)) := by
  obtain ⟨hfd,hi,f,hf⟩ := hF
  have hw : f ∈ R.compactCartanWeightSpace (hilbertGKModule R F).lieAction lam :=
    hf.2.2.symm ▸ Submodule.mem_span_singleton_self f
  have he := IsCompactCartanCover.compactAction_exp_of_eigen (hilbertGKModule R F) (ht.2 X.property)
    (R.mem_compactCartanWeightSpace.mp hw X)
  have hn : (f.val : F.Space) ≠ 0 := fun h => hf.1 (Subtype.ext h)
  exact fun y => Subtype.ext (central_eigenvector_scalar hi hc hn (congrArg Subtype.val he) y.val)

variable [ConnectedSpace G]

theorem IsLimitOfDiscreteSeries.hasCartanCentralAction (h : R.IsLimitOfDiscreteSeries t lam Δ δ) :
    R.HasCartanCentralAction t lam δ := by
  intro Γ hΓ X hX y
  have ht := h.1
  have hΔ := h.2.2.1
  have hd := h.2.2.2.1
  obtain ⟨μ,_,hdμ,ms,bs,m,π,hπ,F,hF,he⟩ :=
    (isLimitOfDiscreteSeries_iff_downwardTranslation ht hΔ hd).mp h
  let := ms
  let := bs
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hz := R.center_le_compactCartanSubgroup t
  obtain ⟨ξ,_,hξ,ha⟩ := discreteSeriesParameterCentreAction R h₀
    R.isInnerType_of_connectedSpace (compactCartanExponential R) hz hπ
  rw [R.positiveRootsOfForm_add_eq_of_dominant t ht hΔ hd hdμ hπ.2.2.1] at hξ
  let k : R.maximalCompact := ⟨R.exp X, R.exp_mem_maximalCompact (ht.2 X.property)⟩
  have hp : (hilbertGKModule R π).HasCompactScalar k (Complex.exp ((lam + μ - rho Δ) X)) := by
    intro v
    have hv := ha ⟨R.exp X,hX⟩ v.val
    rw [hξ X _ rfl] at hv
    exact Subtype.ext hv
  have hx := hp.translation (hF.central_exp ht X hX)
    (R.compactCartanCentralCharacter ht hΔ lam) R.isInnerType_of_connectedSpace
  have ha' : Complex.exp ((lam + μ - rho Δ) X) * Complex.exp ((-μ) X) =
      Complex.exp ((lam - rho Γ) X) := by
    have hr := exp_rho_sub_eq_one_of_central ht hΔ hΓ X hX
    rw [← mul_one (Complex.exp ((lam - rho Γ) X)), ← hr, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply]
    abel
  rw [ha'] at hx
  obtain ⟨e,he⟩ := he
  have hk : (hilbertGKModule R δ).HasCompactScalar k (Complex.exp ((lam - rho Γ) X)) := by
    intro v
    apply e.injective
    exact (he.1 k v).trans ((hx (e v)).trans (map_smul e _ v).symm)
  have hm : Set.EqOn (δ.action (R.exp X) : δ.Space → δ.Space)
      (fun x : δ.Space => Complex.exp ((lam - rho Γ) X) • x)
      (harishChandraSpace R δ.toFrechet : Set δ.toFrechet.Space) :=
    fun x hx => congrArg Subtype.val (hk ⟨x,hx⟩)
  exact congrFun (Continuous.ext_on (dense_harishChandraSpace R δ.toFrechet)
    (δ.action (R.exp X)).continuous (continuous_const.smul continuous_id) hm) y

/-- A common parameter forces the same central action on the full Hilbert sum. -/
theorem HasLimitSumAt.hasCartanCentralAction {n : ℕ} (h : R.HasLimitSumAt.{u,v,i,w} t lam δ n) :
    R.HasCartanCentralAction t lam δ := by
  obtain ⟨_,_,_,ρ,⟨f,hf,_,hs⟩,hρ⟩ := h
  intro Γ hΓ X hX y
  obtain ⟨v,hv⟩ := hs y
  change ∑ a, f a (v a) = y at hv
  rw [← hv, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨_,ha⟩ := (hρ a).2
  rw [← (hf a).2, ha.hasCartanCentralAction Γ hΓ X hX, map_smul]

end RealReductiveGroup
end Langlands.RealReductive
