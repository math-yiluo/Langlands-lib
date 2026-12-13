import Langlands.BaseChange.Unitary.UnramifiedFourierRows
import Langlands.BaseChange.Unitary.UnramifiedJacquetDimensionProof
import Langlands.BaseChange.Unitary.UnramifiedJacquetSpecializationProof
import Langlands.Representation.Jacquet.SemisimpleDensityProof

/-! # Descent of equivariant Laurent endomorphisms to the group algebra -/
noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage

open CompactSections

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
variable [NonarchimedeanGroup G] [LocallyCompactSpace G]
variable {M : RationalBorelModel k B} {H : OpenSubgroup G}
variable {χ₀ : B.UnitaryParameters} (e : ∀ χ : B.UnitaryParameters, Fixed H χ₀ ≃ₗ[ℂ] Fixed H χ)
  (he : ∀ χ κ f, row H χ κ (e χ f) = row H χ₀ κ f)

open Jacquet.Localization

private theorem intertwine_algebra {χ ψ : B.UnramifiedCharacter} (A : WeylIntertwiner χ ψ)
    (c : MonoidAlgebra ℂ G) (v : B.principalSeries χ) :
    A ((B.principalSeries χ).representation.asAlgebraHom c v) =
      (B.principalSeries ψ).representation.asAlgebraHom c (A v) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, LinearMap.add_apply, hc, hd]
  | single g a => rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      Representation.IntertwiningMap.isIntertwining _ _ A]

variable {T : TorusCoordinates B} {R : RootData T} [Finite B.W]
  [SecondCountableTopology G] [MulAction B.W B.UnitaryParameters]
  (hI : UnramifiedBorelIwasawaDecomposition M) (hB : B.IsIwasawa)
  (RM : RationalRootModel M R) (hR : Function.Injective R.action)
  (hU : IsLimitOfCompactSubgroups B.borel.U)
  (hact : ∀ (w : B.W) (χ : B.UnitaryParameters), (w • χ).val.toMonoidHom = χ.val.weylCharacter w)
  (A : ∀ (w : B.W) (χ : B.UnitaryParameters), WeylIntertwiner χ.val (w • χ).val)
  (hA : ∀ (w : B.W) (χ : B.UnitaryParameters) f, B.IsStandardSphericalVector χ.val f → B.IsStandardSphericalVector
    (w • χ).val (A w χ f))
  (E : B.UnitaryParameters → Module.End ℂ (Fixed H χ₀))
  (hE : ∀ w χ f, ∃ f', A w χ (sectionMap e χ f) = sectionMap e (w • χ) f' ∧
    A w χ (sectionMap e χ (E χ f)) = sectionMap e (w • χ) (E (w • χ) f'))
  (hLaur : ∀ (ℓ : Module.Dual ℂ (Fixed H χ₀)) f, (fun χ => ℓ (E χ f)) ∈ laurent B)

include he hI hB RM hR hU hact hA hE hLaur

set_option maxHeartbeats 1000000 in
private theorem match_relations [Module.Finite ℂ (Fixed H χ₀)] (g : G) :
    ∃ c : MonoidAlgebra ℂ G, ∀ f : Fixed H χ₀,
      let ρ := (B.principalSeries χ₀.val).representation
      ρ g (sectionMap e χ₀ (E χ₀ f)) - ρ.asAlgebraHom c (sectionMap e χ₀ f) ∈
        relations ρ B.borel.U 1 := by
  let L (χ : B.UnitaryParameters) := (ev χ.val g).comp ((sectionMap e χ).comp (E χ))
  obtain ⟨c, hc⟩ := realize e he hI L (fun f => eval_section e he hI (fun χ => E χ f)
    (fun κ => hLaur (row H χ₀ κ) f) g)
  refine ⟨c, fun f => ?_⟩
  let ρ (χ : B.UnitaryParameters) := (B.principalSeries χ.val).representation
  let v (χ : B.UnitaryParameters) := ρ χ g (sectionMap e χ (E χ f)) -
    (ρ χ).asAlgebraHom c (sectionMap e χ f)
  obtain ⟨J, hJ⟩ := common_level e (fun χ => E χ f) (MonoidAlgebra.of ℂ G g)
  simp only [Representation.asAlgebraHom_of] at hJ
  obtain ⟨K, hK⟩ := common_level e (fun _ => f) c
  refine unramifiedJacquetSpecialization R inferInstance hR hU (J ⊓ K) v ?_ ?_ ?_ χ₀
  · intro χ x
    dsimp only [v]
    rw [map_sub]
    exact congrArg₂ (· - ·) (hJ χ ⟨x, x.property.1⟩) (hK χ ⟨x, x.property.2⟩)
  · intro x
    change (fun χ : B.UnitaryParameters => ev χ.val x (v χ)) ∈ laurent B
    simp only [v, ρ, map_sub, ev_translate]
    exact (laurent B).sub_mem (eval_section e he hI (fun χ => E χ f)
      (fun κ => hLaur (row H χ₀ κ) f) (x * g)) (eval_algebra e he hI (fun _ => f)
      (fun κ => (laurent B).algebraMap_mem (row H χ₀ κ f)) c x)
  · intro χ hχ
    refine free_test χ.val hχ (unramifiedJacquetDimension R M RM χ.val) (fun w => (w • χ).val)
      (fun w => hact w χ) (fun w => A w χ) (hB.sphericalVector χ.val)
      (fun w => (hA w χ _ (hB.isStandardSphericalVector_sphericalVector χ.val)).2) (v χ) ?_
    intro w
    obtain ⟨z, hz, hz'⟩ := hE w χ f
    change ev (w • χ).val 1 (A w χ (v χ)) = 0
    dsimp only [v, ρ]
    rw [map_sub, Representation.IntertwiningMap.isIntertwining _ _ (A w χ), intertwine_algebra,
      hz, hz', map_sub, ev_translate, one_mul, hc, sub_eq_zero]
    rfl

set_option maxHeartbeats 1000000 in
theorem descent [Module.Finite ℂ (Fixed H χ₀)]
    (hs : Representation.IsSemisimpleRepresentation (B.principalSeries χ₀.val).representation) :
    ∃ c : MonoidAlgebra ℂ G, ∀ f : Fixed H χ₀,
      (B.principalSeries χ₀.val).representation.asAlgebraHom c (sectionMap e χ₀ f) =
        sectionMap e χ₀ (E χ₀ f) := by
  classical
  let b := Module.finBasis ℂ (Fixed H χ₀)
  let ρ := (B.principalSeries χ₀.val).representation
  have hsep : ∀ v, (∀ g, ev χ₀.val 1 (ρ g v) = 0) → v = 0 := by
    intro v hv
    apply principalSeries_eq_of_eval_level hI
    intro κ
    change ev χ₀.val κ v = ev χ₀.val κ 0
    rw [map_zero, ← one_mul (κ : G)]
    exact hv κ
  obtain ⟨c, hc⟩ := Jacquet.semisimpleDensity ρ B.borel.U (ev χ₀.val 1) hs (ev_U χ₀.val) hsep
    (fun i => sectionMap e χ₀ (b i)) (fun i => sectionMap e χ₀ (E χ₀ (b i))) (by
      intro g
      obtain ⟨d, hd⟩ := match_relations e he hI hB RM hR hU hact A hA E hE hLaur g
      exact ⟨d, fun i => hd (b i)⟩)
  have heq : (ρ.asAlgebraHom c).comp (sectionMap e χ₀) = (sectionMap e χ₀).comp (E χ₀) :=
    b.ext hc
  exact ⟨c, fun f => LinearMap.congr_fun heq f⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.FourierImage
