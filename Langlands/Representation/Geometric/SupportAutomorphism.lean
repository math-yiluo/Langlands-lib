import Langlands.Analysis.Local.QuotientAutomorphismStatement
import Langlands.BaseChange.SigmaInducedIntertwiner
import Langlands.Representation.Geometric.OrbitRestriction

/-! # Automorphisms of the support filtration and its orbit restrictions -/

noncomputable section

namespace Langlands.Geometric

open Induction QuotientIntegration

universe uR uG uV uW

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {P Q : Subgroup G} (α : G ≃ₜ* G)
  (hP : ∀ g : G, α g ∈ P ↔ g ∈ P) (hQ : ∀ g : G, α g ∈ Q ↔ g ∈ Q)

include hQ in
/-- A fixed orbit representative makes its coset orbit invariant under the automorphism. -/
theorem cosetOrbit_quotientAutomorphism_mem {w : G} (hw : α w = w)
    {x : Induction.LeftQuotient P} (hx : x ∈ cosetOrbit P Q w) :
    quotientAutomorphism P α hP x ∈ cosetOrbit P Q w := by
  obtain ⟨q, rfl⟩ := hx
  refine ⟨subgroupAutomorphism Q α hQ q, ?_⟩
  change quotientMap P (w⁻¹ * α (q : G)) = quotientMap P (α (w⁻¹ * (q : G)))
  rw [map_mul, map_inv, hw]

include hQ in
/-- Any initial orbit union is stable when all its representatives are fixed. -/
theorem OrderedDoubleCosets.quotientAutomorphism_mem_initialOrbits
    {m : ℕ} (s : OrderedDoubleCosets P Q m) (hw : ∀ j, α (s.representative j) = s.representative j)
    (i : Fin (m + 1)) {x : Induction.LeftQuotient P} (hx : x ∈ s.initialOrbits i) :
    quotientAutomorphism P α hP x ∈ s.initialOrbits i := by
  obtain ⟨j, hj, hx⟩ := hx
  exact ⟨j, hj, cosetOrbit_quotientAutomorphism_mem α hP hQ (hw j) hx⟩

include hP in
/-- Restriction of the automorphism to `Q` preserves the stabilizer of a fixed representative. -/
theorem orbitStabilizer_subgroupAutomorphism_mem_iff {w : G} (hw : α w = w) (q : Q) :
    subgroupAutomorphism Q α hQ q ∈ orbitStabilizer P Q w ↔ q ∈ orbitStabilizer P Q w := by
  change w⁻¹ * α (q : G) * (w⁻¹)⁻¹ ∈ P ↔ w⁻¹ * (q : G) * (w⁻¹)⁻¹ ∈ P
  simp only [inv_inv]
  have heq : w⁻¹ * α (q : G) * w = α (w⁻¹ * (q : G) * w) := by
    rw [map_mul, map_mul, map_inv, hw]
  rw [heq, hP]

/-- The induced automorphism of the orbit stabilizer. -/
def orbitStabilizerAutomorphism {w : G} (hw : α w = w) : orbitStabilizer P Q w ≃ₜ*
    orbitStabilizer P Q w :=
  subgroupAutomorphism (orbitStabilizer P Q w) (subgroupAutomorphism Q α hQ)
    (orbitStabilizer_subgroupAutomorphism_mem_iff α hP hQ hw)

/-- The stabilizer map into the inducing group commutes with the restricted automorphisms. -/
theorem stabilizerToInducing_orbitStabilizerAutomorphism {w : G} (hw : α w = w)
    (q : orbitStabilizer P Q w) :
    stabilizerToInducing P Q w (orbitStabilizerAutomorphism α hP hQ hw q) =
      subgroupAutomorphism P α hP (stabilizerToInducing P Q w q) := by
  apply Subtype.ext
  rw [stabilizerToInducing_apply, subgroupAutomorphism_apply, stabilizerToInducing_apply]
  change w⁻¹ * α (q.val : G) * w = α (w⁻¹ * (q.val : G) * w)
  rw [map_mul, map_mul, map_inv, hw]

variable {R : Type uR} [CommRing R] {V : Type uV} [AddCommGroup V] [Module R V]
  {W : Type uW} [AddCommGroup W] [Module R W]
  {ρ : Representation R P V} {τ : Representation R P W}
  (T : V →ₗ[R] W)

include hP hQ in
/-- Pointwise transport of a section preserves a support prefix when the
automorphism fixes the orbit representatives. -/
theorem OrderedDoubleCosets.support_of_eval_transport
    {m : ℕ} (s : OrderedDoubleCosets P Q m) (hw : ∀ j, α (s.representative j) = s.representative j)
    (i : Fin (m + 1)) (f : SmoothFunctions P ρ) (f' : SmoothFunctions P τ)
    (h : ∀ x, eval P τ f' (α x) = T (eval P ρ f x))
    (hf : ∀ x, eval P ρ f x ≠ 0 → quotientMap P x ∈ s.initialOrbits i) :
    ∀ x, eval P τ f' x ≠ 0 → quotientMap P x ∈ s.initialOrbits i := by
  intro x hx
  have hx' : eval P ρ f (α.symm x) ≠ 0 := by
    intro hz
    apply hx
    simpa only [α.apply_symm_apply, hz, map_zero] using h (α.symm x)
  have hwx := s.quotientAutomorphism_mem_initialOrbits α hP hQ hw i (hf _ hx')
  change quotientMap P (α (α.symm x)) ∈ s.initialOrbits i at hwx
  rwa [α.apply_symm_apply] at hwx

variable (hT : ∀ p v, T (ρ p v) = τ (subgroupAutomorphism P α hP p) (T v))

include hQ in
/-- Transport of a covariant section preserves any support step whose representatives are fixed. -/
theorem OrderedDoubleCosets.support_transportSmoothFunction
    {m : ℕ} (s : OrderedDoubleCosets P Q m) (hw : ∀ j, α (s.representative j) = s.representative j)
    (i : Fin (m + 1)) (f : SmoothFunctions P ρ)
    (hf : ∀ x, eval P ρ f x ≠ 0 → quotientMap P x ∈ s.initialOrbits i) :
    ∀ x, eval P τ (transportSmoothFunction P α.toMulEquiv α.symm.continuous
      (subgroupAutomorphism P α hP).toMulEquiv (fun _ => rfl) T hT f) x ≠ 0 →
      quotientMap P x ∈ s.initialOrbits i := by
  apply s.support_of_eval_transport α hP hQ T hw i f _ ?_ hf
  intro x
  change T (eval P ρ f (α.symm (α x))) = T (eval P ρ f x)
  rw [α.symm_apply_apply]

/-- Restriction of a transported section equals transport of the restricted section. -/
theorem smoothOrbitRestriction_transportSmoothFunction {w : G} (hw : α w = w)
    (f : SmoothFunctions P ρ) :
    smoothOrbitRestriction P Q w τ
        (transportSmoothFunction P α.toMulEquiv α.symm.continuous
          (subgroupAutomorphism P α hP).toMulEquiv (fun _ => rfl) T hT f) =
      transportSmoothFunction (orbitStabilizer P Q w)
        (subgroupAutomorphism Q α hQ).toMulEquiv (subgroupAutomorphism Q α hQ).symm.continuous
        (orbitStabilizerAutomorphism α hP hQ hw).toMulEquiv (fun _ => rfl) T
        (fun q v => by
          change T (ρ (stabilizerToInducing P Q w q) v) =
            τ (stabilizerToInducing P Q w (orbitStabilizerAutomorphism α hP hQ hw q)) (T v)
          rw [stabilizerToInducing_orbitStabilizerAutomorphism]
          exact hT _ _) (smoothOrbitRestriction P Q w ρ f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext q
  change T (eval P ρ f (α.symm (w⁻¹ * (q : G)))) =
    T (eval P ρ f (w⁻¹ * α.symm (q : G)))
  have hw' : α.symm w = w :=
    (congrArg α.symm hw).symm.trans (α.symm_apply_apply w)
  rw [map_mul, map_inv, hw']

end Langlands.Geometric
