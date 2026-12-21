import Langlands.Endoscopy.Weighted.LocalCosetComparison
import Langlands.Endoscopy.Weighted.ScalarDiscriminant
import Langlands.Endoscopy.Weighted.StandardPrimeDescent
import Langlands.Endoscopy.Weighted.UnramifiedStage

/-! # Prime descent data from scalar extension of local families -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.LocalLieFamily
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard PrimeDescent
open scoped RationalLie GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  (U : LocalLieFamily C e) (b : RegularParameter π ρ S)

/-- One period for the translation lattices of all classes of a stable orbit. -/
def translationPeriod : ℕ :=
  letI := Fintype.ofFinite (U.family.data b).C
  ∏ c : (U.family.data b).C, (U.stabilizerTorus b c).period

theorem translationPeriod_pos : 0 < U.translationPeriod b := by
  unfold translationPeriod
  exact Finset.prod_pos fun c _ => (U.stabilizerTorus b c).period_pos

theorem period_dvd_translationPeriod (c : (U.family.data b).C) :
    (U.stabilizerTorus b c).period ∣ U.translationPeriod b := by
  let := Fintype.ofFinite (U.family.data b).C
  exact Finset.dvd_prod_of_mem (fun t => (U.stabilizerTorus b t).period) (Finset.mem_univ c)

/-- Integral scalar extension with rationally conjugate representatives in the Levi. -/
structure ScalarComparison (P : UnramifiedStage F) {π' : UnramifiedQuotient P.K Γ}
    {C' : LocalLevi π' ρ S} (U' : LocalLieFamily C' e) (b' : RegularParameter π' ρ S) where
  extension : LeviExtension C.i C'.i
  alignment : TorusAlignment C C' extension
  integral : (C.B.baseChangeValued P.K).Iso C'.B extension.ambient
  classes : (U.family.data b).C ≃ (U'.family.data b').C
  conjugate (c) : ∃ n : rationalPoints C'.M,
    U'.leviPoint b' (classes c) = n • extension.leviLie (U.leviPoint b c)

variable {P : ℕ → UnramifiedStage F} {π' : ∀ ℓ, UnramifiedQuotient (P ℓ).K Γ}
  {C' : ∀ ℓ, LocalLevi (π' ℓ) ρ S} {U' : ∀ ℓ, LocalLieFamily (C' ℓ) e}
  {b' : ∀ ℓ, RegularParameter (π' ℓ) ρ S}

/-- The class comparisons give descent data as soon as the extension degrees
respect the translation period and the coefficients agree at large primes. -/
def primeFamily {m : ℕ} (hm : 0 < m) (hd : U.translationPeriod b ∣ m)
    (hr : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → Module.finrank F (P ℓ).K = degree m ℓ)
    (hs : U.Standard) (hs' : ∀ ℓ, (U' ℓ).Standard)
    (A : ∀ ℓ, U.ScalarComparison b (P ℓ) (U' ℓ) (b' ℓ))
    (w : (U.family.data b).C → ℂ) (w' : ∀ ℓ, ((U' ℓ).family.data (b' ℓ)).C → ℂ)
    (hw : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → ∀ c, w c = w' ℓ ((A ℓ).classes c)) :
    LieSumData.PrimeFamily (D := U.family.data b)
      (A := fun ℓ => (U' ℓ).family.data (b' ℓ)) m (U.family.measures b) w
      (fun ℓ => (U' ℓ).family.measures (b' ℓ)) w' where
  classes ℓ := (A ℓ).classes
  coeff := hw
  cosets c := U.normalizedCosets b c hs
  normalized c := U.normalizedCosets_normalized b c hs
  Λ c := (U.stabilizerTorus b c).Parameters
  B _ := U.weightModule
  fg _ := U.weightModule_fg
  order c := by
    filter_upwards with ℓ _
    obtain ⟨n, hn⟩ := (A ℓ).conjugate c
    exact (A ℓ).extension.discriminant_order (P ℓ).ord _ _ _
      (TorusAlignment.point_conjugate U (U' ℓ) b (b' ℓ) c ((A ℓ).classes c) n hn)
  compare c := by
    filter_upwards [hr, eventually_gt_atTop m] with ℓ hℓ hgt hp
    obtain ⟨n, hn⟩ := (A ℓ).conjugate c
    refine ⟨_, (U' ℓ).normalizedCosets_normalized (b' ℓ) ((A ℓ).classes c) (hs' ℓ), ?_⟩
    exact U.cosetComparison (A ℓ).alignment (U' ℓ) b (b' ℓ) c ((A ℓ).classes c) hs (hs' ℓ)
      (A ℓ).integral (P ℓ).le_inertia (P ℓ).frobenius (P ℓ).generates (P ℓ).ord n
      (TorusAlignment.point_conjugate U (U' ℓ) b (b' ℓ) c ((A ℓ).classes c) n hn) (hℓ hp)
      ((degree_modEq hm hp hgt).of_dvd ((U.period_dvd_translationPeriod b c).trans hd))

end Langlands.Endoscopy.Weighted.LocalLieFamily

namespace Langlands.Endoscopy.Weighted.RootInduction.LocalData
open GroupScheme Nonstandard PrimeDescent

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
  (L : E.LocalData A π e) (b : RegularParameter π ρ S)

/-- Scalar comparisons of the ordinary family and every induced family,
with compatibility of the character in the ordinary sum. -/
structure ScalarLift (P : UnramifiedStage F) where
  quotient : UnramifiedQuotient P.K Γ
  data : E.LocalData A quotient e
  parameter : RegularParameter quotient ρ S
  standard : data.U.Standard
  standards (i) : (data.Ui i).Standard
  ordinary : L.U.ScalarComparison (E.image b) P data.U (E.image parameter)
  induced (i) : (L.Ui i).ScalarComparison ((A i).restrict.map b) P (data.Ui i)
    ((A i).restrict.map parameter)
  character (c) : L.character b c = data.character parameter (ordinary.classes c)

/-- Descent needs lifts only in degrees congruent to one modulo a fixed
positive integer. The upper equations need only hold above a residue bound. -/
theorem equation_of_scalar_lifts (h : L.U.Standard) (hi : ∀ i, (L.Ui i).Standard)
    {t : ℕ} (ht : 0 < t) (N : ℕ)
    (lift : ∀ P : UnramifiedStage F, Module.finrank F P.K ≡ 1 [MOD t] →
      ∃ R : L.ScalarLift b P, N < LocalField.residueCardinality P.K →
        R.data.Equation R.parameter) : L.Equation b := by
  classical
  let := Fintype.ofFinite E.Row
  let m₀ := L.U.translationPeriod (E.image b)
  let f := fun i : E.Row => (L.Ui i).translationPeriod ((A i).restrict.map b)
  let m := t * (m₀ * ∏ i, f i)
  have hm : 0 < m := Nat.mul_pos ht (Nat.mul_pos (L.U.translationPeriod_pos _)
    (Finset.prod_pos fun i _ => (L.Ui i).translationPeriod_pos _))
  let P := UnramifiedStage.atIndex F m
  have hdeg (ℓ : ℕ) : Module.finrank F (P ℓ).K ≡ 1 [MOD t] :=
    (UnramifiedStage.congruence F m ℓ).of_dvd (dvd_mul_right _ _)
  choose R heq using fun ℓ => lift (P ℓ) (hdeg ℓ)
  have hr := UnramifiedStage.eventual_finrank F hm
  have hd : m₀ * (∏ i, f i) ∣ m := dvd_mul_left _ _
  let B : L.PrimeExtensions b (fun ℓ => (R ℓ).data) (fun ℓ => (R ℓ).parameter) := {
    m := m
    positive := hm
    residue := UnramifiedStage.eventual_residue F hm
    ordinary := L.U.primeFamily (E.image b) hm ((dvd_mul_right _ _).trans hd) hr h
      (fun ℓ => (R ℓ).standard) (fun ℓ => (R ℓ).ordinary) _ _
      (Eventually.of_forall fun ℓ _ => (R ℓ).character)
    induced := fun i => (L.Ui i).primeFamily ((A i).restrict.map b) hm
      ((Finset.dvd_prod_of_mem f (Finset.mem_univ i)).trans ((dvd_mul_left _ _).trans hd))
      hr (hi i) (fun ℓ => (R ℓ).standards i) (fun ℓ => (R ℓ).induced i) _ _
      (Eventually.of_forall fun _ _ _ => rfl) }
  exact B.equation N (Eventually.of_forall fun ℓ _ => heq ℓ)

end Langlands.Endoscopy.Weighted.RootInduction.LocalData
