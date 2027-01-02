import Langlands.Covering.KazhdanPatterson.KPLeviNormalizedHilbert

/-! # Genuine normalized induction of a Levi summand -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000
set_option maxRecDepth 1024
set_option synthInstance.maxHeartbeats 8000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open GeneralLinear ClosedSemidirect
open NumberField IsDedekindDomain KTheory Global Covering.GenuineAutomorphic
open GlobalClassFieldTheory.Reciprocity PrimitiveAdelicHeight KPArchRadial
open _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ} (C : KPTraceCoverData hζ (r+1) c)
  (B : BlockShape (r+1))
local notation "G" => C.datum.cocycle.Extension
local notation "q" => kpNumberFieldAdelicProjection C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace G := C.datum.adelicTopology
private local instance : IsTopologicalGroup G := C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : T2Space (AdelicGL K (r+1)) := adelicGL_t2Space K (r+1)
local notation "cov" => adelicProjection_cover C.datum C.levels C.proj
private local instance : T2Space G := (cov).t2Space

open NormalizedTwoCocycle.Extension (inl)
variable {C B} {V : Finset (Global.FinitePlace K)}
/-- The central coefficients act by the character of the trace cover. -/
def AdelicUnitaryAction.IsGenuine {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : C.AdelicUnitaryAction H) : Prop :=
  ∀ (a : rootsOfUnity n K) (x : H), π.action (inl C.datum.cocycle a) x = (C.ε.val a : ℂ) • x

section General
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  (ρ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) B) Z)
  (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

theorem normalizedHilbertInduction_genuine
    (h : ∀ (a : rootsOfUnity n K) z, ρ (coveredLeviCoefficient
      (kpNumberFieldAdelicProjection C.datum) B (inl C.datum.cocycle)
      (kpNumberFieldAdelicProjection_inl C.datum) a) z = (C.ε.val a : ℂ) • z) :
    (C.normalizedHilbertInduction B ρ hρ).unitary.IsGenuine :=
  fun a => C.normalizedHilbertInduction_central B ρ hρ
    (coveredLeviCoefficient (kpNumberFieldAdelicProjection C.datum) B (inl C.datum.cocycle)
      (kpNumberFieldAdelicProjection_inl C.datum) a) (C.datum.cocycle.inl_mem_center a)
    (C.ε.val a : ℂ) (h a)
end General

theorem normalizedHilbertInduction_hasDenseSections
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (D : C.LeviSectionFamily)
    (ρ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) D.shape) Z)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (e : Z ≃ₗ[ℂ] D.space)
    (hV : C.IsUniformOutside V) (he : ∀ v : {w // w ∉ V}, ∀ m z,
      e (ρ (C.twistedLeviEmbedding v.val D.shape m) z) = D.action v.val m (e z)) :
    (C.normalizedHilbertInduction D.shape ρ hρ).unitary.HasDenseSections hV D :=
  (C.normalizedHilbertInduction D.shape ρ hρ).hasDenseSections
    (matchesLocalInduction_normalized D ρ hρ e hV he)

namespace LeviSummand
variable {Q : C.LeviQuotientData B} (S : C.LeviSummand B Q)

/-- Normalized induction of a genuine irreducible summand of the adelic Levi quotient. -/
def induced : HilbertCoinduction (C.normalizedInducing B S.action S.norm_action) :=
  C.normalizedHilbertInduction B S.action S.norm_action

theorem induced_coefficient : S.induced.unitary.IsGenuine :=
  normalizedHilbertInduction_genuine S.action S.norm_action S.action_coefficient

variable {k : ℕ} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {Q' : C.LeviQuotientData (kpLeviShape l hs)} (A : C.LeviSummand (kpLeviShape l hs) Q')

theorem induced_hasDenseSections (hk : 1 < k) (hV : C.IsUniformOutside V) :
    A.induced.unitary.HasDenseSections hV (A.sectionFamily hk) :=
  letI := A.completeSpace
  normalizedHilbertInduction_hasDenseSections (Z := A.val) (A.sectionFamily hk)
    A.action A.norm_action (LinearEquiv.refl ℂ A.val) hV (fun _ _ _ => rfl)

end LeviSummand
end Langlands.KazhdanPatterson.KPTraceCoverData
