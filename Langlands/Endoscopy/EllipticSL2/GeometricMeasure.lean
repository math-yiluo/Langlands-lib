import Langlands.Endoscopy.EllipticSL2.GeometricOrbit

/-! # Transport of the two elliptic orbital integrals to a stable orbital family -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.Endoscopy.EllipticSL2.Geometric

open TwistedConjugacy StableOrbit

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- Extend a function by zero off the fixed points. -/
def test (K : Type) [Field K] [Algebra F K] (f : SL(2, F) → ℂ) (p : Point K) :=
  Function.extend (extend F K) f (fun _ => 0) p.mat

omit [IsGalois F K] in
theorem test_point (f : SL(2, F) → ℂ) (δ : SL(2, F)) :
    test K f (point F K δ).val = f δ :=
  (extend_injective F K).extend_apply f (fun _ => 0) δ

theorem fixed_conj (a δ : SL(2, F)) :
    (fixedEquiv F K a)⁻¹ • (point F K δ).val = (point F K (a⁻¹ * δ * a)).val := by
  apply Point.ext
  change (extend F K a)⁻¹ * extend F K δ * ((extend F K a)⁻¹)⁻¹ = extend F K (a⁻¹ * δ * a)
  rw [inv_inv, map_mul, map_mul, map_inv]

theorem fixedCentralizer (a δ : SL(2, F)) :
    a ∈ orbitCentralizer δ ↔ fixedEquiv F K a ∈
      MulAction.stabilizer (fixedGroup (K ≃ₐ[F] K) (SL(2, K))) (point F K δ).val := by
  conv_rhs => rw [← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff]
  change a⁻¹ * δ * a = δ ↔ _
  rw [fixed_conj]
  exact ⟨fun h => by rw [h], fun h => extend_injective F K (congrArg Point.mat h)⟩

variable {d : F} {z : Torus d} {δ : SL(2, F)}
  {g : Transporter (SL(2, K)) (base K z)}

/-- The two left quotients are identified by extending representatives. -/
def quotientEquiv (h : g.val • (base K z).val = (point F K δ).val) :
    orbitQuotient δ ≃ OrbitQuotient (SL(2, K)) (base K z) g := by
  refine Quotient.congr (fixedEquiv F K).toEquiv ?_
  intro a b
  rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, h]
  rw [fixedCentralizer (K := K), map_mul, map_inv]
  rfl

theorem pullback (h : g.val • (base K z).val = (point F K δ).val) (f : SL(2, F) → ℂ) :
    ActionOrbital.orbitFunction (fixedGroup (K ≃ₐ[F] K) (SL(2, K)))
      (g.val • (base K z).val) (test K f) ∘ quotientEquiv h =
        twistedOrbitFunction (MonoidHom.id _) δ f := by
  funext q
  induction q using Quotient.ind with
  | _ a =>
    change test K f ((fixedEquiv F K a)⁻¹ • (g.val • (base K z).val)) = f (a⁻¹ * δ * a)
    rw [h, fixed_conj, test_point]

variable [TopologicalSpace F]

attribute [local instance high] orbitMeasurable

/-- Transport the Borel structure on the matrix centralizer quotient. -/
@[instance_reducible] def quotientSpace (h : g.val • (base K z).val = (point F K δ).val) :
    MeasurableSpace (OrbitQuotient (SL(2, K)) (base K z) g) :=
  MeasurableSpace.comap (quotientEquiv h).symm (borel (orbitQuotient δ))

def quotientMeasurable (h : g.val • (base K z).val = (point F K δ).val) :
    letI := quotientSpace h
    orbitQuotient δ ≃ᵐ OrbitQuotient (SL(2, K)) (base K z) g :=
  letI := quotientSpace h
  { toEquiv := quotientEquiv h
    measurable_toFun := by
      apply measurable_comap_iff.mpr
      simpa only [Equiv.symm_comp_self] using (measurable_id : Measurable (id : orbitQuotient δ → _))
    measurable_invFun := comap_measurable _ }

theorem integral_transport (h : g.val • (base K z).val = (point F K δ).val)
    (ν : Measure (orbitQuotient δ)) (f : SL(2, F) → ℂ) :
    letI := quotientSpace h
    ActionOrbital.orbitalIntegral (fixedGroup (K ≃ₐ[F] K) (SL(2, K)))
      (g.val • (base K z).val) (ν.map (quotientMeasurable h)) (test K f) = orbitalIntegral δ ν f := by
  let _ := quotientSpace h
  unfold ActionOrbital.orbitalIntegral orbitalIntegral twistedOrbitalIntegral
  rw [integral_map_equiv]
  exact congrArg (fun φ => ∫ x, φ x ∂ν) (pullback h f)

theorem integrable_transport (h : g.val • (base K z).val = (point F K δ).val)
    (ν : Measure (orbitQuotient δ)) (f : SL(2, F) → ℂ) :
    letI := quotientSpace h
    Integrable (ActionOrbital.orbitFunction (fixedGroup (K ≃ₐ[F] K) (SL(2, K)))
      (g.val • (base K z).val) (test K f)) (ν.map (quotientMeasurable h)) ↔
      Integrable (twistedOrbitFunction (MonoidHom.id _) δ f) ν := by
  let _ := quotientSpace h
  rw [integrable_map_equiv]
  exact iff_of_eq (congrArg (fun φ => Integrable φ ν) (pullback h f))

variable (K) [CharZero F] [IsAlgClosed K] [Fact (¬ IsSquare d)] {u : Fˣ}
  (hl : LocalClasses d) (hz : z.val.val.im ≠ 0) (hu : u ∉ normSubgroup d)
  (ν : OrbitMeasures z u)

/-- One transporter to each prescribed endpoint. -/
def representative (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool) :
    Transporter (SL(2, K)) (base K z) :=
  (exists_transporter K hz u i).choose

omit [TopologicalSpace F] in
theorem endpoint (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool) :
    (representative K hz u i).val • (base K z).val = (point F K (orbitRep z u i)).val :=
  (exists_transporter K hz u i).choose_spec

/-- Each rational class receives the pushforward of its own quotient measure. -/
def family (hl : LocalClasses d) (hz : z.val.val.im ≠ 0) (hu : u ∉ normSubgroup d)
    (ν : OrbitMeasures z u) : OrbitalFamily (SL(2, K)) (base K z) where
  repr c := representative K hz u ((twoClasses K hl hz hu).symm c)
  class_repr c := (class_of_transporter K hl hz hu _ _ (endpoint K hz u _)).trans
    ((twoClasses K hl hz hu).apply_symm_apply c)
  measurableSpace c := quotientSpace (endpoint K hz u ((twoClasses K hl hz hu).symm c))
  measure c :=
    let i := (twoClasses K hl hz hu).symm c
    letI := quotientSpace (endpoint K hz u i)
    (ν i).map (quotientMeasurable (endpoint K hz u i))

theorem family_integral (f : SL(2, F) → ℂ) (c : RationalClasses (SL(2, K)) (base K z)) :
    classIntegral _ _ (family K hl hz hu ν) (test K f) c =
      orbitValue ν f ((twoClasses K hl hz hu).symm c) :=
  integral_transport (endpoint K hz u ((twoClasses K hl hz hu).symm c)) (ν _) f

theorem family_integrable (f : SL(2, F) → ℂ) :
    PairIntegrable ν f ↔ ∀ c : RationalClasses (SL(2, K)) (base K z),
      let A := family K hl hz hu ν
      letI := A.measurableSpace c
      Integrable (ActionOrbital.orbitFunction (fixedGroup (K ≃ₐ[F] K) (SL(2, K)))
        ((A.repr c).val • (base K z).val) (test K f)) (A.measure c) := by
  constructor
  · intro h c
    exact (integrable_transport (endpoint K hz u ((twoClasses K hl hz hu).symm c)) (ν _) f).mpr (h _)
  · intro h i
    obtain ⟨c, rfl⟩ := (twoClasses K hl hz hu).symm.surjective i
    exact (integrable_transport (endpoint K hz u ((twoClasses K hl hz hu).symm c)) (ν _) f).mp (h c)

theorem stable_sum (f : SL(2, F) → ℂ) :
    letI := Finite.of_equiv Bool (twoClasses K hl hz hu)
    stableOrbitalIntegral _ _ (family K hl hz hu ν) (test K f) =
      orbitValue ν f false + orbitValue ν f true := by
  let _ := Finite.of_equiv Bool (twoClasses K hl hz hu)
  let _ := Fintype.ofFinite (RationalClasses (SL(2, K)) (base K z))
  unfold stableOrbitalIntegral
  rw [← Equiv.sum_comp (twoClasses K hl hz hu), Fintype.sum_bool]
  simp only [family_integral, Equiv.symm_apply_apply, add_comm]

end Langlands.Endoscopy.EllipticSL2.Geometric
