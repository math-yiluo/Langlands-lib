import Langlands.BaseChange.AuxiliarySupercuspidalCoefficient
import Langlands.BaseChange.CyclicInductionAuxiliaryMatchingStatement
import Langlands.Representation.Smooth.SmallRealizationProof

/-!
# Supercuspidal coefficients in every carrier universe

A matrix coefficient, with a smooth functional, of a representation is also a matrix
coefficient, with a smooth functional, of every equivalent representation. For an actual p-adic
field `F`, every irreducible smooth representation of `GL_N(F)` has an equivalent irreducible
smooth realization in any carrier universe (`padicIrreducibleSmoothSmallRealization`). Hence the
coefficients of `ResidueRigidity.IsSupercuspidalCoefficient` lie in
`supercuspidalMatrixCoefficientSpan` for every carrier universe.
-/

noncomputable section

namespace Langlands.BaseChange.ResidueRigidity

universe u uV

/-- **Transport of a matrix coefficient along an equivalence.** -/
theorem exists_smoothDual_matrixCoefficient_eq {G : Type*} [Group G] [TopologicalSpace G]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ)
    (ℓ : Module.Dual ℂ V) (hℓ : IsSmoothVector ρ.dual ℓ) (w : V) :
    ∃ ℓ' : SmoothDual σ,
      matrixCoefficient σ ℓ'.val (e.toIntertwiningMap w) = matrixCoefficient ρ ℓ w := by
  refine ⟨⟨ℓ ∘ₗ e.symm.toIntertwiningMap.toLinearMap, ?_⟩, ?_⟩
  · obtain ⟨M, hM⟩ := hℓ
    refine ⟨M, ?_⟩
    rw [fixedVectors, Representation.mem_invariants] at hM ⊢
    intro k
    apply LinearMap.ext
    intro x
    have h1 := LinearMap.congr_fun (hM k) (e.symm.toIntertwiningMap x)
    change ℓ (ρ ((k : G)⁻¹) (e.symm.toIntertwiningMap x)) = ℓ (e.symm.toIntertwiningMap x) at h1
    change ℓ (e.symm.toIntertwiningMap (σ ((k : G)⁻¹) x)) = ℓ (e.symm.toIntertwiningMap x)
    rw [e.symm.toIntertwiningMap.isIntertwining]
    exact h1
  · funext g
    change ℓ (e.symm.toIntertwiningMap (σ g (e.toIntertwiningMap w))) = ℓ (ρ g w)
    rw [e.symm.toIntertwiningMap.isIntertwining]
    congr 2
    exact e.toLinearEquiv.symm_apply_apply w

attribute [local instance] Langlands.Unramified.heckeFieldTopology
  Langlands.Unramified.heckeFieldValuativeRel Langlands.Unramified.heckeFieldLocalField

/-- **Change of carrier universe.** Over an actual p-adic field, a supercuspidal matrix
coefficient with carrier in the universe of the field lies in the span of supercuspidal
coefficients with carriers in any universe. -/
theorem mem_supercuspidalMatrixCoefficientSpan {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {N : ℕ} {f : GeneralLinear N F.Carrier → ℂ} (hf : IsSupercuspidalCoefficient f) :
    f ∈ supercuspidalMatrixCoefficientSpan.{u, uV} F.Carrier N := by
  obtain ⟨V, _, _, ρ, hsm, hirr, hsc, ℓ, w, hℓ, rfl⟩ := hf
  obtain ⟨σ, hσ, ⟨e⟩⟩ := padicIrreducibleSmoothSmallRealization.{u, u, uV} p F
    F.canonicalTopologicalData N (SmoothRep.of ρ hsm) hirr
  obtain ⟨ℓ', hℓ'⟩ := exists_smoothDual_matrixCoefficient_eq e ℓ hℓ w
  exact Submodule.subset_span
    ⟨⟨σ, hσ, GeneralLinear.isSupercuspidal_of_equiv e hsc⟩, e.toIntertwiningMap w, ℓ', hℓ'.symm⟩

theorem span_isSupercuspidalCoefficient_le {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (N : ℕ) :
    Submodule.span ℂ {f : GeneralLinear N F.Carrier → ℂ | IsSupercuspidalCoefficient f} ≤
      supercuspidalMatrixCoefficientSpan.{u, uV} F.Carrier N :=
  Submodule.span_le.2 fun _ hf => mem_supercuspidalMatrixCoefficientSpan F hf

end Langlands.BaseChange.ResidueRigidity
