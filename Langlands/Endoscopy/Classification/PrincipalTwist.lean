import Langlands.Endoscopy.Classification.PrincipalCycle
import Langlands.Endoscopy.Classification.ResidualGLTests
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.CyclicInductionTwistLiftProof
import Langlands.TraceFormula.LocalTraceGroupTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Twist.SubquotientProof

/-! # Determinant twists of principal GL extensions -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.PrincipalData
open HarmonicAnalysis MeasureTheory BaseChange
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v w i g r o a l

/-- A single nonzero matrix coefficient determines the scalar comparing
extensions of equivalent irreducible admissible representations. -/
theorem conjugate_extension {G : Type*} [Group G] [TopologicalSpace G]
    {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G U} (e : ρ.Equiv σ)
    (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible) (θ : MulAut G)
    (A : V ≃ₗ[ℂ] V) (C : U ≃ₗ[ℂ] U)
    (hA : ∀ z v, A (ρ z v) = ρ (θ z) (A v)) (hC : ∀ z v, C (σ z v) = σ (θ z) (C v))
    (hn : ∃ (v : V) (ℓ : U →ₗ[ℂ] ℂ), ℓ (e.toLinearEquiv (A v)) ≠ 0 ∧
      ℓ (C (e.toLinearEquiv v)) = ℓ (e.toLinearEquiv (A v))) :
    e.toLinearEquiv.conj A.toLinearMap = C.toLinearMap := by
  let E := e.toLinearEquiv
  have he (z : G) (v : V) : E (ρ z v) = σ z (E v) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' z) v
  let F := ((E.trans C).trans E.symm).trans A.symm
  have hF (z : G) (v : V) : F (ρ z v) = ρ z (F v) := by
    apply A.injective
    apply E.injective
    change E (A (A.symm (E.symm (C (E (ρ z v)))))) = E (A (ρ z (F v)))
    rw [A.apply_symm_apply, E.apply_symm_apply, he, hC, hA, he]
    change _ = σ (θ z) (E (A (A.symm (E.symm (C (E v))))))
    rw [A.apply_symm_apply, E.apply_symm_apply]
  let T : ρ.IntertwiningMap ρ := ⟨F.toLinearMap, fun z ↦ LinearMap.ext (hF z)⟩
  obtain ⟨c,hc,_⟩ := admissibleSchur_scalarEndomorphism ρ ha hi T
  have heq (v : V) : C (E v) = c • E (A v) := by
    have hv : A.symm (E.symm (C (E v))) = c • v :=
      congrArg (fun f : ρ.IntertwiningMap ρ ↦ f v) hc
    simpa only [A.apply_symm_apply, E.apply_symm_apply, map_smul] using
      congrArg (fun w ↦ E (A w)) hv
  obtain ⟨v, ℓ, hne, hnorm⟩ := hn
  change ℓ (C (E v)) = ℓ (E (A v)) at hnorm
  rw [heq, map_smul, smul_eq_mul] at hnorm
  have hc1 : c = 1 := mul_right_cancel₀ hne (hnorm.trans (one_mul _).symm)
  apply LinearMap.ext
  intro u
  change E (A (E.symm u)) = C u
  simpa only [E.apply_symm_apply, hc1, one_smul] using (heq (E.symm u)).symm

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}
    (L : B.PrincipalData.{u,v,w,i,g,r,o,a} x) (Q : B.PrincipalData.{u,v,w,i,g,r,o,a} y)
    {b : Multiset B.C.Block} (η : B.C.U →* ℂˣ)

/-- Matrix coordinates on the first group and equivalence with the pulled
back representation on the second group, with one normalization test. -/
structure TwistTransport (b : Multiset B.C.Block) where
  chart : GLTestChart.{u,v,w,g,l} B.C b L.glGroup.X
  smooth : B.C.character η
  iso : L.glGroup.X ≃ₜ* Q.glGroup.X
  measure : MeasurePreserving iso L.glGroup.haar Q.glGroup.haar
  equiv : (Langlands.twist (chart.detTwist η) L.model).Equiv (Q.model.comp iso.toMonoidHom)
  compatible : ∀ z, iso (L.twist z) = Q.twist (iso z)
  invariant : ∀ z, chart.detTwist η (L.twist z) = chart.detTwist η z
  normalized : ∃ (v : L.glGroup.model L.rep) (ℓ : (Q.glGroup.model Q.rep) →ₗ[ℂ] ℂ),
    ℓ (equiv.toLinearEquiv (L.extension v)) ≠ 0 ∧
    ℓ (Q.extension (equiv.toLinearEquiv v)) = ℓ (equiv.toLinearEquiv (L.extension v))

namespace TwistTransport
variable {L Q η} (T : L.TwistTransport.{u,v,w,i,g,r,o,a,l} Q η b)

abbrev action := Langlands.twist (T.chart.detTwist η) L.model

theorem admissible : IsAdmissible T.action :=
  isAdmissible_of_equiv T.equiv.symm (isAdmissible_comp_continuousMulEquiv Q.model T.iso Q.rep.property)

theorem extension : T.equiv.toLinearEquiv.conj L.extension.toLinearMap = Q.extension.toLinearMap := by
  refine conjugate_extension T.equiv T.admissible
    ((isIrreducible_twist_iff _ _).mpr L.rep.val.exists_eq.choose_spec.choose) L.twist
    L.extension Q.extension ?_ ?_ T.normalized
  · intro z v
    change L.extension ((T.chart.detTwist η z : ℂ) • L.model z v) =
      (T.chart.detTwist η (L.twist z) : ℂ) • L.model (L.twist z) (L.extension v)
    rw [map_smul, T.invariant, L.intertwines]
  · intro z v
    change Q.extension (Q.model (T.iso z) v) = Q.model (T.iso (L.twist z)) (Q.extension v)
    rw [T.compatible]
    exact Q.intertwines _ _

/-- Pull back along the group identification, then weight by the determinant character. -/
def send (f : SchwartzBruhat Q.glGroup.X) : SchwartzBruhat L.glGroup.X :=
  schwartzBruhatWeight _ (T.chart.smooth η T.smooth) (Hecke.TestFunction.pullback T.iso.toHomeomorph f)

theorem send_apply (f : SchwartzBruhat Q.glGroup.X) (z : L.glGroup.X) :
    T.send f z = f (T.iso z) * (T.chart.detTwist η z : ℂ) := rfl

theorem character_eq (f : SchwartzBruhat Q.glGroup.X) : Q.character f = L.character (T.send f) := by
  have h := isAdmissible_comp_continuousMulEquiv Q.model T.iso Q.rep.property
  unfold character
  rw [← TraceFormula.twistedDistribution_pullback_groupIso _ _ T.iso T.measure _ _ h,
    ← T.extension, twistedDistribution_eq_of_equivalent _ T.admissible h T.equiv,
    twistedDistribution_twist_eq_weight _ _ (T.chart.smooth η T.smooth) _ L.rep.property]
  rfl

end TwistTransport
end Langlands.Endoscopy.Classification.PacketTable.PrincipalData
