import Langlands.Endoscopy.Weighted.LeviDerivedInjection
import Langlands.Endoscopy.Weighted.LieSplittingRestriction
import Langlands.GroupScheme.Reductive.RootKernelCenter

/-! # Restriction to the derived subgroup of the covering Levi -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.LieSplitting
open GroupScheme GeometricLie GaloisPointComparison TorusAbelianization LeviCoverIndexProof StableOrbit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {S : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.X.hom]
  (c : AlgebraicFundamentalGroup.Choice F S) {x : Fixed K S}
  {A : Type} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]
  (p : LieSplitting (Points K S) x A)

/-- Use the original Lie point with the action restricted through the
projection. This retains any central summand of that point. -/
@[instance_reducible] def derivedAction : MulAction (Points K c.cover) (Additive (lieKernel S K)) :=
  MulAction.compHom _ (projection K c)

theorem derivedCompatible :
    letI := derivedAction (K := K) c
    SMulDistribClass (K ≃ₐ[F] K) (Points K c.cover) (Additive (lieKernel S K)) := by
  let := derivedAction (K := K) c
  constructor
  intro σ a z
  change σ • (projection K c a • z) = projection K c (σ • a) • σ • z
  have h : projection K c (σ • a) = σ • projection K c a :=
    (conjugate_comp (c.covering ≫ c.derivedInclusion) σ a).symm
  rw [h,smul_distrib_smul]

variable [IsAlgClosed K]

/-- Remove the central part of the conjugator by a stabilizer element.
This element leaves every normalizer word unchanged by conjugation. -/
theorem central_offset : ∃ (g : Points K c.cover) (u : isotropy (Points K S) x),
    projection K c g = p.g * u.val ∧ ∀ b : Points K S, u.val⁻¹ * b * u.val = b := by
  obtain ⟨g,z,hz,hg⟩ := c.isCover.exists_central_mul_lift (K := K) p.g
  change p.g = z * projection K c g at hg
  have hfix : z ∈ isotropy (Points K S) x :=
    Lie.adjoint_eq_self_of_mem_scheme_center S z hz x.val
  refine ⟨g, ⟨z⁻¹,(isotropy (Points K S) x).inv_mem hfix⟩,?_,?_⟩
  · change _ = p.g * z⁻¹
    rw [hg,(commute_of_mem_center hz _).eq,mul_inv_cancel_right]
  · intro b
    change (z⁻¹)⁻¹ * b * z⁻¹ = b
    rw [inv_inv,(commute_of_mem_center hz _).eq,mul_inv_cancel_right]

/-- Construct the restriction when the two kinds of pinned products
are in the commutator subgroup of the geometric points. -/
def restrictDerived (h : IsSimplyConnected c.derived)
    (hr : ∀ σ, (p.r σ).val ∈ commutator (Points K S))
    (hn : ∀ σ, p.n σ ∈ commutator (Points K S)) :
    letI := derivedAction (K := K) c
    letI := derivedCompatible (K := K) c
    p.Restriction (Points K c.cover) x :=
  letI := derivedAction (K := K) c
  letI := derivedCompatible (K := K) c
  let g := (central_offset c p).choose
  let u := (central_offset c p).choose_spec.choose
  let eg := (central_offset c p).choose_spec.choose_spec
  let lift := commutator_le_projection c K h
  { «ι» := projection K c
    inj := projection_injective c K h
    equiv := fun σ a => (conjugate_comp (c.covering ≫ c.derivedInclusion) σ a).symm
    stab := fun _ => Iff.rfl
    u := u
    g := g
    pin := eg.1
    r := fun σ => (lift (hr σ)).choose
    n := fun σ => (lift (hn σ)).choose
    coroot := fun σ => (lift (hr σ)).choose_spec
    word := fun σ => (lift (hn σ)).choose_spec.trans (eg.2 (p.n σ)).symm }

theorem restrictDerived_incl (h : IsSimplyConnected c.derived)
    (hr : ∀ σ, (p.r σ).val ∈ commutator (Points K S))
    (hn : ∀ σ, p.n σ ∈ commutator (Points K S)) :
    letI := derivedAction (K := K) c
    letI := derivedCompatible (K := K) c
    (p.restrictDerived c h hr hn).ι = projection K c := rfl

end Langlands.Endoscopy.Weighted.LieSplitting
