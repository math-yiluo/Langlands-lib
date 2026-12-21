import Langlands.Endoscopy.Weighted.PositiveCosets
import Langlands.Endoscopy.Weighted.TorusOrderDescent
import Langlands.Endoscopy.Weighted.HeightVolumes

/-! # Descent for ordinary rows with positive subgroup normalization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Filter LieSumData
open Langlands.Ngo.Nonstandard Nonstandard QuotientIntegration
open scoped CategoryTheory.MonObj ValuativeRel

universe u u' v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- One ordinary row with a common torus and transport of measure for all classes. -/
structure PositiveRow (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ρ : Γ →* D.datum.Aut) (S : Set D.I)
    (e : V ≃ₗ[ℝ] RealCocharacters D) where
  π : UnramifiedQuotient F Γ
  C : LocalLevi π ρ S
  U : LocalLieFamily C e
  b : RegularParameter π ρ S
  closed (c : (U.family.data b).C) : U.ClosedOrbit b c
  T : CommGroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine T.X.left]
  torus : IsTorus T.toGrp
  f : (U.family.data b).TorusIdentifications T
  dt : pointMeasure T
  induced : InducedByTorus f dt (U.family.measures b)

attribute [instance] PositiveRow.affine

namespace PositiveRow
variable {ρ : Γ →* D.datum.Aut} {S : Set D.I} {e : V ≃ₗ[ℝ] RealCocharacters D}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type u'} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (R : PositiveRow F ρ S e) (Q : PositiveRow E ρ S e)

abbrev data := R.U.family.data R.b

def value : ℂ := R.data.positiveValue (R.U.family.measures R.b)

def order : ℕ := compactOrder R.T R.torus

def cosets (c : R.data.C) := R.U.torusCosets R.b c (R.closed c) R.f R.torus

def disc (c : R.data.C) : F := lieDiscriminant F (R.data.point c)

theorem value_eq :
    letI := Fintype.ofFinite R.data.C
    R.value = (R.order : ℂ)⁻¹ * ∑ c,
      (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (R.disc c)) : ℂ) *
        (R.cosets c).count := R.U.positiveValue_eq_count R.b R.closed R.induced R.torus

/-- Fixed point and transport data for one extension of degree `n`. The `⊤` in
`comparison` imposes no restriction on the values of the weights. -/
structure Extension (n : ℕ) where
  card : LocalField.residueCardinality E = LocalField.residueCardinality F ^ n
  char : ringChar 𝓀[E] = ringChar 𝓀[F]
  fixed : TorusFixedPoints R.T Q.T n
  persist : R.C.CharactersPersist Q.C
  classes : R.data.C ≃ Q.data.C
  ord (c : R.data.C) : FML.ord E (Q.disc (classes c)) = FML.ord F (R.disc c)
  comparison (c : R.data.C) : ∃ (Λ : Type u) (_ : Group Λ),
    Nonempty ((R.cosets c).Comparison (Q.cosets (classes c)) n ⊤ Λ)

/-- All coset weights in the extension rows are controlled by a single finitely
generated group obtained from the heights in the base row. -/
theorem exists_fg_errors :
    ∃ B : Submodule ℤ ℂ, B.FG ∧
      ∀ {K : Type u'} [Field K] [ValuativeRel K] [TopologicalSpace K]
        [IsNonarchimedeanLocalField K] (A : PositiveRow K ρ S e) {ℓ r : ℕ}
        (X : R.Extension A (ℓ ^ r)), Nat.Prime ℓ → ∀ c, ∃ b ∈ B,
          (A.cosets (X.classes c)).count - (R.cosets c).count = ℓ • b := by
  obtain ⟨B, hB, hmem⟩ := LocalLevi.exists_fg_weightedUnit.{u,u',v,w} R.C e R.U.height
  refine ⟨B, hB, ?_⟩
  intro K _ _ _ _ A ℓ r X hp c
  obtain ⟨Λ, inst, ⟨Y⟩⟩ := X.comparison c
  have Z : (R.cosets c).Comparison (A.cosets (X.classes c)) (ℓ ^ r) B Λ :=
    { Y with
      mem := fun y =>
        hmem A.C A.U.height X.persist (A.U.orbit A.b) (X.classes c) (leftQuotientMap _ y.out) }
  exact Z.error hp


open PrimeDescent

/-- Descend the positive-normalized values when the field and coset data are
available at all sufficiently large primes. -/
theorem primeDescent (m : ℕ) {K : ℕ → Type u'} [∀ ℓ, Field (K ℓ)]
    [∀ ℓ, ValuativeRel (K ℓ)] [∀ ℓ, TopologicalSpace (K ℓ)]
    [∀ ℓ, IsNonarchimedeanLocalField (K ℓ)] (A : ∀ ℓ, PositiveRow (K ℓ) ρ S e)
    (h : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → Nonempty (R.Extension (A ℓ) (degree m ℓ))) :
    PrimeDescent (fun ℓ => (A ℓ).value) R.value := by
  let := Fintype.ofFinite R.data.C
  have hi : PrimeDescent (fun ℓ => ((A ℓ).order : ℂ)⁻¹) (R.order : ℂ)⁻¹ := by
    apply inv_nat (n := fun ℓ => (A ℓ).order) (compactOrder_pos R.torus)
    filter_upwards [h] with ℓ hx hp
    obtain ⟨X⟩ := hx hp
    exact X.fixed.compactOrder_modEq R.torus (A ℓ).torus hp X.char
  obtain ⟨B, hB, herr⟩ := exists_fg_errors.{u,u',v,w} R
  have hdata : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → ∃ (d : R.data.C → K ℓ) (z : R.data.C → ℂ),
      (A ℓ).value = ((A ℓ).order : ℂ)⁻¹ * ∑ c,
        (Real.sqrt (LocalField.residueNormalizedAbsoluteValue (K ℓ) (d c)) : ℂ) * z c ∧
      (∀ c, FML.ord (K ℓ) (d c) = FML.ord F (R.disc c)) ∧
      (∀ c, ∃ b ∈ B, z c - (R.cosets c).count = ℓ • b) := by
    filter_upwards [h] with ℓ hx hp
    obtain ⟨X⟩ := hx hp
    refine ⟨fun c => (A ℓ).disc (X.classes c), fun c => ((A ℓ).cosets (X.classes c)).count,
      ?_, X.ord, herr (A ℓ) X hp⟩
    let := Fintype.ofFinite (A ℓ).data.C
    rw [(A ℓ).value_eq]
    exact congrArg (_ * ·) (Fintype.sum_equiv X.classes _ _ (fun _ => rfl)).symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdata
  choose! d z hz using hN
  have hd (c : R.data.C) := sqrt_absoluteValue m (R.disc c) (E := K) (fun ℓ => d ℓ c) (by
    filter_upwards [h, eventually_ge_atTop N] with ℓ hx hl hp
    exact ⟨(hx hp).some.card, (hz ℓ hl hp).2.1 c⟩)
  have hc (c : R.data.C) : PrimeDescent (fun ℓ => z ℓ c) (R.cosets c).count := by
    refine ⟨B, hB, ?_⟩
    filter_upwards [eventually_ge_atTop N] with ℓ hl hp
    exact ⟨1, Nat.coprime_one_right _, by rw [one_smul]; exact (hz ℓ hl hp).2.2 c⟩
  rw [R.value_eq]
  apply (hi.mul (PrimeDescent.sum
    (f := fun ℓ c => (Real.sqrt (LocalField.residueNormalizedAbsoluteValue (K ℓ) (d ℓ c)) : ℂ) *
      z ℓ c)
    (x := fun c => (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (R.disc c)) : ℂ) *
      (R.cosets c).count) (fun c => (hd c).mul (hc c)))).congr
  filter_upwards [eventually_ge_atTop N] with ℓ hl hp using (hz ℓ hl hp).1.symm

end PositiveRow
end Langlands.Endoscopy.Weighted
