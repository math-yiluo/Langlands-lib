import Langlands.Endoscopy.Classification.LocalPlaneCharts
import Langlands.Endoscopy.TwistedGL.StandardWhittakerStatement

/-! # Whittaker normalization on the ordinary plane -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy
open Aubert.ActualCutComplex GeneralLinear TwistedAubert Whittaker HarmonicAnalysis
open Shimura.KottwitzDual
universe u v w i g r o a

theorem twist_two_scalar {K : Type u} [Field K] (f : GeneralLinear 2 K) :
    Shimura.KottwitzDual.twist 2 K f = GeneralLinear.scalar (determinant f⁻¹) * f := by
  apply (mul_inv_eq_iff_eq_mul).mp
  apply Units.ext
  ext i j
  change (signedAntidiagonal 2 K * (f⁻¹).val.transpose *
    (signedAntidiagonal 2 K).transpose * (f⁻¹).val) i j =
    Matrix.scalar (Fin 2) ((f⁻¹).val.det) i j
  rw [Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, signedAntidiagonal, show Fin.rev (0 : Fin 2) = 1 by rfl,
      show Fin.rev (1 : Fin 2) = 0 by rfl] <;> ring

theorem TwistedGL.IsWhittakerOperator.eq_id_of_fixed {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {θ : G ≃* G}
    {I : Representation ℂ G V} {N : Subgroup G} {χ : N →* ℂˣ} {T : V ≃ₗ[ℂ] V}
    (h : TwistedGL.IsWhittakerOperator θ I N χ T)
    (he : ∀ g v, I g v = I (θ g) v) (v : V) : T v = v := by
  obtain ⟨Ω, ⟨S⟩⟩ := h.2.1
  let U : WhittakerTwist θ I Ω :=
    ⟨LinearEquiv.refl ℂ _, S.nonzero, he, fun _ => rfl⟩
  rw [← h.2.2 Ω U]
  rfl

namespace TwistedAubert.GLComplex
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {H : E.TopologicalData}
    {n : ℕ} (X : GLComplex.{u,v} H n)

set_option maxHeartbeats 700000 in
theorem plane_term_fixed (hn : n = 2)
    (hθ : ∀ g, X.θ g = Shimura.KottwitzDual.twist n E.Carrier g)
    (hT : ∀ v, X.T v = v) (s : Cuts n) :
    letI := H.topology
    let I := (finiteTerm.{u,v} E H (shape s) X.A X.finite).val
    ∀ g v, I.representation g v = I.representation (X.θ g) v := by
  subst n
  let := H.topology
  let := H.generalLinearTopologicalGroup 2
  intro I g v
  let j : {t : Cuts 2 // t.card = s.card} := ⟨s,rfl⟩
  let z : (diagram H (action H X.A)).Degree s.card := Function.update 0 j v
  have hz : z j = v := Function.update_self _ _ _
  have he : X.traceDiagram.ρ s.card g z = X.traceDiagram.ρ s.card (X.θ g) z :=
    (X.plane_op ⟨hθ,hT⟩ _ _).symm.trans ((X.equivariant s.card g z).trans
      (congrArg (X.traceDiagram.ρ s.card (X.θ g)) (X.plane_op ⟨hθ,hT⟩ _ z)))
  have hc := congrFun he j
  change I.representation g (z j) = I.representation (X.θ g) (z j) at hc
  exact (congrArg (I.representation g) hz.symm).trans
    (hc.trans (congrArg (I.representation (X.θ g)) hz))

end TwistedAubert.GLComplex

namespace Classification.PadicPlane.Charts
open Langlands.Weil.Local TwistedGL
open scoped PadicField.CanonicalLocalField
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {B : PacketTable.{u,v,w,i,g,max (u+1) r,o} (W := localWeilGroup F) none}
    {x : Key (W := localWeilGroup F) none}
    {D : B.Transfers.{u,v,w,i,g,max (u+1) r,o,a}} {s : B.Swap x}
    (Q : Charts F D s)

abbrev induced :=
  let C := shape (n := x.G.degree) Finset.univ
  let H := F.canonicalTopologicalData
  (H.normalizedParabolicInductionFunctor C).obj ((H.normalizedJacquetFunctor C).obj Q.input)

/-- The old model is Whittaker normalized. The new extension descends
from the normalized operator on the complete-flag induction. -/
structure WhittakerQuotient (ψ : UnitaryAdditiveCharacter F.Carrier) where
  central : ∀ (a : F.Carrierˣ) v, Q.input.representation (GeneralLinear.scalar a) v = v
  distinct : ¬ Nonempty (Q.input ≅ Q.output)
  old : IsWhittakerOperator Q.complex.θ.toMulEquiv Q.input.representation
    (upperUnipotent x.G.degree F.Carrier) (entrywiseCharacter ψ.complex x.G.degree)
    (D.gl s.original).extension
  T : Q.induced ≃ₗ[ℂ] Q.induced
  standard : IsWhittakerOperator Q.complex.θ.toMulEquiv Q.induced.representation
    (upperUnipotent x.G.degree F.Carrier) (entrywiseCharacter ψ.complex x.G.degree) T
  q : Q.induced ⟶ Q.output
  surj : Function.Surjective (SmoothRep.hom q)
  descent : ∀ v, (D.gl x).extension (SmoothRep.hom q v) = SmoothRep.hom q (T v)

private theorem scalar_twist {K : Type u} [Field K] {n : ℕ} (h : n = 2)
    (f : GeneralLinear n K) :
    Shimura.KottwitzDual.twist n K f = GeneralLinear.scalar (determinant f⁻¹) * f := by
  subst n
  exact twist_two_scalar _

set_option maxHeartbeats 900000 in
theorem plane_of_whittaker (hn : x.G.degree = 2) {ψ : UnitaryAdditiveCharacter F.Carrier}
    (W : Q.WhittakerQuotient ψ) : Q.Plane := by
  have hT : ∀ v, (D.gl s.original).extension v = v := by
    apply W.old.eq_id_of_fixed
    intro g v
    change Q.input.representation g v = Q.input.representation (Q.complex.θ g) v
    rw [Q.complex_pinned, scalar_twist hn, map_mul, Module.End.mul_apply, W.central]
  refine ⟨hT, ?_, W.distinct, ?_⟩
  · intro v
    obtain ⟨w, rfl⟩ := W.surj v
    have he : W.T w = w := W.standard.eq_id_of_fixed
      (Q.complex.plane_term_fixed hn Q.complex_pinned hT Finset.univ) w
    exact (W.descent w).trans (congrArg (SmoothRep.hom W.q) he)
  · exact SmoothRep.isSubquotient_iff_exists.mpr
      ⟨Q.induced, 𝟙 _, W.q, Function.injective_id, W.surj⟩

end Classification.PadicPlane.Charts
end Langlands.Endoscopy
