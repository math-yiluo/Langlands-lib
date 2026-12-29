import Langlands.Endoscopy.GenericIntertwining.UnitaryNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasureTransportProof
import Langlands.Endoscopy.GenericIntertwining.ConjugateComparison
import Langlands.Endoscopy.GenericIntertwining.NormalizingFactorTransport
import Langlands.Endoscopy.GenericIntertwining.ProjectionValuationCompact
import Langlands.Endoscopy.GenericIntertwining.SplitBCParabolicsFinite
import Langlands.Endoscopy.Classical.TitsUnitaryClassificationProof
import Langlands.Representation.Aubert.General.RationalLeviRegularity

/-! # Proof of `UnitaryNormalizedConjugationStatement` -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v w y

namespace UnitaryNormalizedConjugation

/-! ### The quasi-split unitary group -/

section Unitary

open ClassicalTits
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{w} p}
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  {b : SplitBC.Family} {n : ℕ}

theorem frame_faithful : (Unitary.frame F E b n).Faithful :=
  ⟨fun _ _ he => Subtype.ext (Units.ext he), rfl, fun _ _ => rfl⟩

/-- The standard Levi subgroup is closed. -/
theorem isClosed_levi (c : EvenOrthogonal.Cuts n) :
    IsClosed ((QuasiSplitUnitary.standardParabolic F E b c).M :
      Set (QuasiSplitUnitary.points F E b n)) :=
  (QuasiSplitUnitary.standardParabolic F E b c).split.isClosed_levi_of_continuous_projection
    (QuasiSplitUnitary.isClosed_standardParabolic F E b c)
    (QuasiSplitUnitary.continuous_standardParabolic_projection F E b c)

/-- Each decomposition with a fixed standard Levi `M` comes from a cut and a signed permutation.
The inverse of the transporter carries the associated standard decomposition to the given one. -/
theorem finite_parabolicsWithLevi (c : EvenOrthogonal.Cuts n) :
    (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E b d)
      (QuasiSplitUnitary.standardParabolic F E b c).M).Finite := by
  classical
  let _ := finite_cuts n
  let _ := finite_signed (SplitBC.size b n)
  let rep : EvenOrthogonal.Cuts n × Signed (SplitBC.size b n) →
      Subgroup (QuasiSplitUnitary.points F E b n) × Subgroup (QuasiSplitUnitary.points F E b n) :=
    fun da => if h : ∃ g, Unitary.Transporter.Carries c da.1 g ∧
        Unitary.Transporter.Factors c da.1 g da.2 then
      (conjugateSubgroup h.choose⁻¹ (QuasiSplitUnitary.standardParabolic F E b da.1).P,
        conjugateSubgroup h.choose⁻¹ (QuasiSplitUnitary.standardParabolic F E b da.1).N)
      else (⊥, ⊥)
  refine Set.Finite.of_finite_image (f := fun Q => (Q.P, Q.N))
    ((Set.finite_range rep).subset ?_) ?_
  · rintro _ ⟨Q, ⟨d, g, hM, hP, hN⟩, rfl⟩
    dsimp only at hM hP hN
    have hg : Unitary.Transporter.Carries c d g⁻¹ := by
      intro h
      change h ∈ (QuasiSplitUnitary.standardParabolic F E b c).M ⊓ ⊤ ↔
        g⁻¹ * h * g⁻¹⁻¹ ∈ (QuasiSplitUnitary.standardParabolic F E b d).M ⊓ ⊤
      rw [inf_top_eq, inf_top_eq, inv_inv, ← hM, mem_conjugateSubgroup]
    obtain ⟨a, ha, -, -⟩ := Unitary.Transporter.classify hg
    have hex : ∃ g', Unitary.Transporter.Carries c d g' ∧ Unitary.Transporter.Factors c d g' a :=
      ⟨g⁻¹, hg, ha⟩
    refine ⟨(d, a), ?_⟩
    simp only [rep, hex]
    obtain ⟨-, -, -, m₀, hm₀, he₀⟩ := hex.choose_spec
    obtain ⟨-, -, m, hm, he⟩ := ha
    set g₀ := hex.choose
    have h1 : (Unitary.frame F E b n).read m₀ * (Unitary.frame F E b n).read m₀⁻¹ = 1 := by
      rw [← Unitary.Transporter.read_mul, mul_inv_cancel]
      rfl
    have hgg : g⁻¹ = g₀ * (m₀⁻¹ * m) := by
      apply Unitary.Transporter.read_inj
      rw [he, Unitary.Transporter.read_mul, Unitary.Transporter.read_mul, he₀, mul_assoc,
        ← mul_assoc ((Unitary.frame F E b n).read m₀), h1, one_mul]
    have ht : m₀⁻¹ * m ∈ (QuasiSplitUnitary.standardParabolic F E b c).M :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_inf.mp hm₀).1)
        (Subgroup.mem_inf.mp hm).1
    -- From g⁻¹ = g₀ t with t ∈ M, the chosen inverse is g₀⁻¹ = t g.
    have heq : g₀⁻¹ = (m₀⁻¹ * m) * g := by
      rw [← inv_inv g, hgg]
      group
    refine Prod.ext ?_ ?_
    · change conjugateSubgroup g₀⁻¹ (QuasiSplitUnitary.standardParabolic F E b d).P = Q.P
      rw [heq, conjugateSubgroup_mul', hP]
      exact conjugateSubgroup_eq_of_forall
        (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer (Q.split.levi_le ht)))
    · change conjugateSubgroup g₀⁻¹ (QuasiSplitUnitary.standardParabolic F E b d).N = Q.N
      rw [heq, conjugateSubgroup_mul', hN]
      exact conjugateSubgroup_eq_of_forall
        (Subgroup.mem_normalizer_iff.mp (Q.split.levi_le_normalizer ht))
  · intro Q _ Q' _ h
    exact LeviParabolic.ext_of_eq (congrArg Prod.fst h) (congrArg Prod.snd h)

end Unitary

end UnitaryNormalizedConjugation

open ClassicalTits UnitaryNormalizedConjugation
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

/-- `UnitaryNormalizedConjugationStatement`, given `UnitaryArthurMeasureTransportStatement`. -/
theorem unitaryNormalizedConjugation_of_measureTransport
    (hT : UnitaryArthurMeasureTransportStatement.{u, w}) :
    UnitaryNormalizedConjugationStatement.{u, v, w, y} := by
  intro p _ F E _ _ _ b n c c' ψ μF Ω C wt pair cont a x K V _ _ π J J' s₀ ha hx hc hKc hKo hxK
    hK hadm _ hJm hJr hJ'm hJ'r R R'
  let i₁ : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E b c).M,
      MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
  let i₂ : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E b c').M,
      MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
  have b₁ : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E b c).M,
      @BorelSpace (WeylQuotient Q.N Q'.N 1) _ (i₁ Q Q') := fun _ _ => @BorelSpace.mk _ _ _ rfl
  have b₂ : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E b c').M,
      @BorelSpace (WeylQuotient Q.N Q'.N 1) _ (i₂ Q Q') := fun _ _ => @BorelSpace.mk _ _ _ rfl
  have hπ : IsSmooth (x.act π) := by
    intro v
    obtain ⟨O, hO⟩ := hadm.1 v
    exact ⟨O.comap x.levi.symm.toMonoidHom x.levi.symm.continuous,
      fun h => hO ⟨x.levi.symm h, OpenSubgroup.mem_comap.mp h.2⟩⟩
  exact SameLeviFamily.conjugates_normalizedValue_of_realizesOn (mD := i₁) (bD := b₁)
    (mE := i₂) (bE := b₂) (finite_parabolicsWithLevi c') hxK hKo hK
    (parabolicsWithLevi_valuation_projection_eq_one _ _ _ (continuous_unitaryBlockValuation F E b c)
      (fun d => ⟨QuasiSplitUnitary.isClosed_standardParabolic F E b d,
        QuasiSplitUnitary.continuous_standardParabolic_projection F E b d⟩) hKc)
    hπ (Plancherel.StandardIntertwining.compactCofinal (isClosed_levi c'))
    (fun _ _ h => h.mem_parabolicsWithLevi_iff _)
    (fun Q _ => ⟨x.push Q, x.transports_push Q⟩) (fun Q₁ _ => ⟨x.pull Q₁, x.transports_pull Q₁⟩)
    (hT F E b n μF c c' a x hx) hJm hJr hJ'm hJ'r _ _
    (fun s Q _ Q' _ Q₁ Q₁' h h' => normalizingFactor_frameWeightData_transport _
      (Unitary.frame F E b n) _ _ x a frame_faithful ha hx hc C wt pair cont s h h') s₀

/-- Arthur's normalized same-Levi operators for a quasi-split unitary group commute with
conjugation by a Weyl lift in `K` whose matrix is a type `A` Tits matrix. -/
theorem unitaryNormalizedConjugation : UnitaryNormalizedConjugationStatement.{u, v, w, y} :=
  unitaryNormalizedConjugation_of_measureTransport unitaryArthurMeasureTransport.{u, w}

end Langlands.Endoscopy.GenericIntertwining
