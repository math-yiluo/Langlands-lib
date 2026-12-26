import Langlands.Endoscopy.Tempered.SplitShellStatement
import Langlands.Endoscopy.Tempered.SplitNilContractionProof
import Langlands.Endoscopy.Tempered.SplitExponentialProof
import Langlands.Endoscopy.Tempered.SplitOrbitScalingProof
import Langlands.Endoscopy.Tempered.ShellDescentProof
import Langlands.Endoscopy.Tempered.TangentAverageProof
import Langlands.Endoscopy.Tempered.ExponentialDirectionProof
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Nilpotent descent by integral contraction and exponential shifts

The module proves `SplitShellStatement`. The compact open subgroup
`lieModel` serves both as the neighborhood of zero and as the
translation level in `shellDescent`. The shell averages come from
`tangentAverage`, whose hypothesis is supplied by the single torus
contraction `splitNilContraction` and by the commutator directions of
`exponentialDirection` in the matrix exponential chart of
`splitExponential`. -/

noncomputable section
open scoped Topology Matrix.Norms.Elementwise
namespace Langlands.Endoscopy.SplitBC
open Filter HarmonicAnalysis Tempered ValuativeRel
attribute [local instance] adjointAction

variable {b : Family} {n : ℕ} {F : Type}

/-- Conjugation on the Lie algebra commutes with multiplication by
scalars of the base field. -/
theorem adjoint_commutes [Field F] (b : Family) (n : ℕ) :
    SMulCommClass (points b n F) F (lieSpace b n F) where
  smul_comm g c x := by
    apply Subtype.ext
    change g.val.val * (c • x.val) * (g.val⁻¹).val =
      c • (g.val.val * x.val * (g.val⁻¹).val)
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Conjugation by a group element is additive on the Lie algebra. -/
theorem adjoint_add [Field F] (g : points b n F) (x y : lieSpace b n F) :
    g • (x + y) = g • x + g • y := by
  apply Subtype.ext
  change g.val.val * (x.val + y.val) * (g.val⁻¹).val =
    g.val.val * x.val * (g.val⁻¹).val + g.val.val * y.val * (g.val⁻¹).val
  rw [mul_add, add_mul]

section Local
variable [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The nilpotent cone of the Lie algebra is closed. -/
theorem closed_nilpotents (b : Family) (n : ℕ) :
    IsClosed {x : lieSpace b n F | IsNilpotent x.val} := by
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  have he : {x : lieSpace b n F | IsNilpotent x.val} =
      {x : lieSpace b n F | x.val ^ size b n = 0} := by
    ext x
    refine ⟨fun hx => ?_, fun h => ⟨_, h⟩⟩
    have hc := sub_eq_zero.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (show IsNilpotent x.val from hx)).eq_zero
    change x.val ^ size b n = 0
    simpa only [hc, Fintype.card_fin, map_pow, Polynomial.aeval_X] using x.val.aeval_self_charpoly
  rw [he]
  exact isClosed_eq (continuous_subtype_val.pow _) continuous_const

/-- A scalar whose powers tend to zero is integral. -/
private theorem integral_of_limit (p : Fˣ)
    (hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0)) :
    (p : F) ∈ (valuation F).integer := by
  have ho : IsOpen ((valuation F).integer : Set F) := (valuation F).isOpen_integer
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop 0).and
    (hp.eventually (ho.mem_nhds (Subring.zero_mem _)))).exists
  change valuation F ((p : F) ^ m) ≤ 1 at hm'
  rw [map_pow] at hm'
  exact le_of_not_gt fun h => (one_lt_pow₀ h hm.ne').not_ge hm'

variable [CharZero F]

/-- The lattice `lieModel` of the Lie algebra is open and compact. -/
theorem lieModel_topology (b : Family) (n : ℕ) :
    IsOpen (lieModel b n F : Set (lieSpace b n F)) ∧
    IsCompact (lieModel b n F : Set (lieSpace b n F)) := by
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_complete F
  let e : lieSpace b n F →ₗ[F] (Index b n × Index b n → F) :=
    { toFun := fun x ij => (scale b n F ij.1 : F)⁻¹ * (x.val ij.1 ij.2 * scale b n F ij.2)
      map_add' := by
        intro x y
        ext ij
        simp only [Submodule.coe_add, Matrix.add_apply, add_mul, mul_add, Pi.add_apply]
      map_smul' := by
        intro c x
        ext ij
        simp only [Submodule.coe_smul_of_tower, Matrix.smul_apply, RingHom.id_apply,
          Pi.smul_apply, smul_eq_mul]
        ring }
  have hi : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    ext i j
    exact mul_right_cancel₀ (Units.ne_zero (scale b n F j))
      (mul_left_cancel₀ (inv_ne_zero (Units.ne_zero (scale b n F i))) (congrFun h (i,j)))
  have emb := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let O := ((valuation F).integer : Set F)
  have ho : IsOpen O := (valuation F).isOpen_integer
  have hc : IsCompact O := IsNonarchimedeanLocalField.isCompact_closedBall F 1
  have he : (lieModel b n F : Set (lieSpace b n F)) =
      e ⁻¹' Set.pi Set.univ (fun _ => O) := by
    ext x
    rw [SetLike.mem_coe, mem_lieModel_iff, Set.mem_preimage, Set.mem_pi]
    exact ⟨fun h ij _ => h ij.1 ij.2, fun h i j => h (i,j) (Set.mem_univ _)⟩
  rw [he]
  exact ⟨(isOpen_set_pi Set.finite_univ fun _ _ => ho).preimage emb.continuous,
    emb.isCompact_preimage (isCompact_univ_pi fun _ => hc)⟩

end Local

namespace SplitShell
variable [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]

private local instance supRing : NormedRing (Mat b n F) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Mat b n F)),
    (inferInstance : Ring (Mat b n F)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra F (Mat b n F) :=
  { (inferInstance : Algebra F (Mat b n F)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete : @CompleteSpace (Mat b n F) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Index b n → Index b n → F))

/-- In the exponential chart, each commutator `y x - x y` is a
first-order orbit direction at `x`. -/
private theorem direction (e : OpenPartialHomeomorph (lieSpace b n F) (points b n F))
    (h₀ : 0 ∈ e.source) (h₁ : e 0 = 1)
    (he : ∀ X ∈ e.source, (e X).val.val = NormedSpace.exp X.val)
    (p : Fˣ) (hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0))
    (y x u : lieSpace b n F) (hu : u.val = y.val * x.val - x.val * y.val) :
    OrbitDirection (points b n F) p x u := by
  let ρ : points b n F →* Mat b n F := (Units.coeHom _).comp (points b n F).subtype
  have hρ : Continuous ρ := Units.continuous_val.comp continuous_subtype_val
  exact exponentialDirection (lieSpace b n F).subtype ρ e Topology.IsEmbedding.subtypeVal
    hρ h₀ h₁ he (fun _ _ => rfl) p hp y x u hu

end SplitShell

set_option maxHeartbeats 800000 in
/-- Descent to the nilpotent cone in the split symplectic and odd
orthogonal Lie algebras. -/
theorem splitShell : SplitShellStatement := by
  intro F _ _ _ _ _ b n
  let _ := adjointAction b n F
  intro _ p R N hp hi hv
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_ultrametric F
  let _ := LocalGalois.localNormedField_complete F
  let _ := locallyCompact_points b n F
  let _ := adjoint_commutes (F := F) b n
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : IsModuleTopology F (lieSpace b n F) := isModuleTopology_submodule _
  let L := lieModel b n F
  obtain ⟨ho, hc⟩ := lieModel_topology (F := F) b n
  refine shellDescent p N L L ho hc R hp (closed_nilpotents b n) hc ho L.zero_mem hi hv ?_
  refine tangentAverage p N L L ho hc hp ho adjoint_add ?_
  obtain ⟨e, _, h₀, h₁, he, _⟩ := splitExponential b n F
  intro x hx hn
  obtain ⟨g, hg, ht⟩ := splitNilContraction b n p (integral_of_limit p hp) x hx.1 hn
  refine ⟨g, hg, fun r hr => ?_⟩
  obtain ⟨u, y, hu, heq⟩ := ht r hr
  exact ⟨u, hu, SplitShell.direction e h₀ h₁ he p hp y x u heq⟩

end Langlands.Endoscopy.SplitBC
