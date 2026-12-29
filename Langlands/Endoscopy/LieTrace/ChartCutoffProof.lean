import Langlands.Endoscopy.LieTrace.OrdinaryBounds
import Langlands.Endoscopy.Generic.TorusSpectrumProof
import Langlands.Endoscopy.Weighted.CommutingLattice
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.LocalField.NonzeroParameter

/-! # Invariant clopen cutoffs detected on every maximal torus -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ValuativeRel
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 5000

namespace ChartCutoff
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {n : ℕ} (ρ : MatrixRepresentation G (Fin n))
    {K : Type u} [Field K] [Algebra F K]

private theorem base (x : Space G) (c : F) :
    ((ρ.kernelDifferential F (c • x)).charpoly.map (algebraMap F K)) =
      (algebraMap F K c • ρ.kernelDifferential K (GeometricLie.extend K G x).val).charpoly := by
  rw [map_smul, ← Matrix.charpoly_map]
  congr 1
  rw [MatrixRepresentation.kernelDifferential_apply, MatrixRepresentation.kernelDifferential_apply]
  change _ = algebraMap F K c • ρ.tangentMatrix K (lieKernelMap G (Algebra.ofId F K) x.toMul)
  rw [ρ.tangentMatrix_naturality]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rfl

private theorem stable_coeff (x y : Space G) (h : y ∈ stable G K x) (c : F) :
    tangentCoefficients ρ (c • x) = tangentCoefficients ρ (c • y) := by
  obtain ⟨g,hg⟩ := h
  unfold tangentCoefficients
  apply congrArg (fun p : Polynomial F => fun i => p.coeff i)
  apply Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  rw [base, base, ← hg, ← map_smul, ← map_smul, ← map_smul]
  exact (Ngo.RegularSemisimple.charpoly_conj ρ g
    (algebraMap F K c • (GeometricLie.extend K G x).val)).symm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

def domain (c : F) : Set (Space G) :=
  {x | ∀ i, tangentCoefficients ρ (c • x) i ∈ 𝒪[F]}

private theorem clopen (c : F) : IsClopen (domain ρ c) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousSMul F (Space G)
  let f : Fin (n + 1) → Space G → F := fun i x => tangentCoefficients ρ (c • x) i
  have h : domain ρ c = ⋂ i, f i ⁻¹' (𝒪[F] : Set F) := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · exact fun hx i => hx i
    · intro hx i
      by_cases hi : i < n + 1
      · exact hx ⟨i,hi⟩
      · unfold tangentCoefficients
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)]
        exact (𝒪[F]).zero_mem
  rw [h]
  have ho : IsClopen (𝒪[F] : Set F) :=
    ⟨(ValuativeRel.valuation F).isClosed_integer, (ValuativeRel.valuation F).isOpen_integer⟩
  refine isClopen_iInter_of_finite fun i => ho.preimage ?_
  have hc : Continuous (fun x : Space G => c • x) := continuous_const_smul (T := Space G) c
  exact (continuous_apply (i : ℕ)).comp ((continuous_tangentCoefficients ρ).comp hc)

private theorem exhaust (x : Space G) : ∃ c ∈ 𝒪[F], c ≠ 0 ∧ x ∈ domain ρ c := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousSMul F (Space G)
  have hz : (0 : Space G) ∈ domain ρ 1 := by
    intro i
    simp only [tangentCoefficients, smul_zero, map_zero, Matrix.charpoly_zero,
      Polynomial.coeff_X_pow]
    split <;> simp
  have h : ∀ᶠ c : F in 𝓝[≠] 0, c • x ∈ domain ρ 1 := by
    have hc : Continuous (fun c : F => c • x) := continuous_id.smul continuous_const
    apply (hc.continuousWithinAt (s := {0}ᶜ) (x := 0)).eventually
    apply (clopen ρ 1).isOpen.mem_nhds
    simpa only [zero_smul] using hz
  have ho : ∀ᶠ c : F in 𝓝[≠] 0, c ∈ 𝒪[F] :=
    mem_nhdsWithin_of_mem_nhds ((ValuativeRel.valuation F).isOpen_integer.mem_nhds (𝒪[F]).zero_mem)
  have := Langlands.LocalField.nhdsNE_zero_neBot F
  have hne : ∀ᶠ c : F in 𝓝[≠] 0, c ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c,hc,hne,hm⟩ := (ho.and (hne.and h)).exists
  refine ⟨c,hc,hne,?_⟩
  simpa only [domain, Set.mem_ofPred_eq, one_smul] using hm

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem integral (z : F) : z ∈ 𝒪[F] ↔ IsIntegral 𝒪[F] (algebraMap F K z) := by
  let f := IsScalarTower.toAlgHom ↥𝒪[F] F K
  change _ ↔ IsIntegral 𝒪[F] (f z)
  rw [isIntegral_algHom_iff f (algebraMap F K).injective, IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun h => ⟨⟨z,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem chart [CharZero F] [IsAlgClosure F K] (hρ : IsClosedSubgroup ρ)
    (c : F) (x : Space G) (X : TorusChart x) : x ∈ domain ρ c ↔ X.Integral K c := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  let T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj X.T
  let σ : MatrixRepresentation T.toGrp (Fin n) := (ρ.restrict X.i).baseChange (algebraBaseMap F K)
  have hσ : IsClosedSubgroup σ := by
    have h : IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap F K)).map (X.i ≫ ρ)) := by
      rw [Functor.map_comp]
      exact (X.maximal.2.1.baseChange _).comp (hρ.baseChange _)
    exact h.comp (IsClosedSubgroup.of_iso _)
  have ht : IsSplitTorus T.toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) X.T X.maximal.1
  let t := (Lie.kernelBaseChangeEquiv F K X.T.toGrp K).symm
    (lieKernelMap X.T.toGrp (Algebra.ofId F K) X.t)
  have he : σ.tangentMatrix K t = ρ.kernelDifferential K (GeometricLie.extend K G x).val := by
    unfold σ t
    rw [MatrixRepresentation.tangentMatrix_baseChange, MulEquiv.apply_symm_apply,
      MatrixRepresentation.tangentMatrix_restrict]
    change _ = ρ.tangentMatrix K (lieKernelMap G (Algebra.ofId F K) x.toMul)
    rw [← X.point, lieKernelTarget_map]
  refine Iff.trans ?_ (Generic.torusSpectrum ↥𝒪[F] T σ ht hσ t (algebraMap F K c))
  change (∀ i, tangentCoefficients ρ (c • x) i ∈ 𝒪[F]) ↔ _
  rw [he, ← base]
  exact forall_congr' fun i => by rw [Polynomial.coeff_map]; exact integral (K := K) _

end ChartCutoff
open ChartCutoff

theorem chartCutoff : ChartCutoffStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ G _ _ _
  obtain ⟨n,ρ,hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  have st (c : F) (x y : Space G) (h : y ∈ stable G K x) : y ∈ domain ρ c ↔ x ∈ domain ρ c := by
    simp only [domain, Set.mem_ofPred_eq, stable_coeff ρ x y h c]
  refine ⟨domain ρ, clopen ρ, ?_, fun c x y h => (st c x y h).symm, chart ρ hρ, exhaust ρ⟩
  intro c g x
  apply st
  refine ⟨GaloisPoint.extend F K G (AffineWeil.sectionsCoeffEquiv F G g), ?_⟩
  rw [GeometricLie.extend_smul]
  rfl

end Langlands.Endoscopy.LieTrace
