import Langlands.Representation.Filtration.SingleSurvivingGrade
import Langlands.Representation.Geometric.CoefficientSupportJacquet
import Langlands.Representation.Plancherel.PolynomialIsolation

/-!
# Polynomial descent into the first Jacquet support step
-/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open CategoryTheory Polynomial

namespace Langlands.Plancherel

universe uR uS uG uV uW

/-- Semilinear transport of a polynomial in an endomorphism. -/
theorem aeval_semilinear_apply {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
    {V : Type uV} {W : Type uW} [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module S W] {σ : R →+* S}
    (L : V →ₛₗ[σ] W) (T : Module.End R V) (T' : Module.End S W)
    (h : ∀ v, L (T v) = T' (L v)) (p : R[X]) (v : V) :
    L (aeval T p v) = aeval T' (p.map σ) (L v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    have hpow (j : ℕ) (v : V) : L ((T ^ j) v) = (T' ^ j) (L v) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', Module.End.mul_apply]
    simp only [Polynomial.map_monomial, aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, map_smulₛₗ, hpow]

section Filtration

variable {R : Type uR} [CommRing R] {G : Type uG} [Monoid G] {A : Rep.{uV} R G}

set_option backward.isDefEq.respectTransparency.types false in
private theorem aeval_mem_previous {n : ℕ} (s : ObjectRepFiltration A n) (z : G)
    (i : Fin n) (p : R[X]) (hp : aeval ((s.gradedRepresentation i).ρ z) p = 0)
    {v : A} (hv : v ∈ s.subrepresentation i.succ) :
    aeval (A.ρ z) p v ∈ s.subrepresentation i.castSucc := by
  let w : (s.subrepresentation i.succ).toSubmodule := ⟨v, hv⟩
  let T := (s.subrepresentation i.succ).toRepresentation z
  let w' := aeval T p w
  have hw : (w' : A) = aeval (A.ρ z) p v := by
    simpa only [w', Polynomial.map_id] using! aeval_semilinear_apply
      (s.subrepresentation i.succ).toSubmodule.subtype T (A.ρ z) (fun _ => rfl) p w
  have hq : (s.gradedProjection i).hom w' = 0 := by
    have h := aeval_semilinear_apply (s.gradedProjection i).hom.toLinearMap T
      ((s.gradedRepresentation i).ρ z)
      (Rep.hom_comm_apply (s.gradedProjection i) z) p w
    simpa only [w', Polynomial.map_id, hp, LinearMap.zero_apply] using! h
  exact hw ▸ (s.gradedProjection_eq_zero_iff i w').mp hq

/-- Annihilators of all grades after the first have a product carrying every
vector into the first step of the actual filtration. -/
theorem aeval_tailProd_mem_first {n : ℕ} (s : ObjectRepFiltration A (n + 1))
    (z : G) (p : ℕ → R[X])
    (hp : ∀ (i : ℕ) (hi : i < n),
      aeval ((s.gradedRepresentation ⟨i + 1, by omega⟩).ρ z) (p i) = 0)
    (v : A) :
    aeval (A.ρ z) (∏ i ∈ Finset.range n, p i) v ∈
      s.subrepresentation ⟨1, by omega⟩ := by
  let F (i : ℕ) := (s.subrepresentation ⟨min (i + 1) (n + 1), by omega⟩).toSubmodule
  have hv : v ∈ F n := by
    simp only [F, min_self]
    change v ∈ s.subrepresentation (Fin.last (n + 1))
    rw [s.subrepresentation_last]
    trivial
  have hstep (i : ℕ) (hi : i < n) (w : A) (hw : w ∈ F (i + 1)) :
      aeval (A.ρ z) (p i) w ∈ F i := by
    let j : Fin (n + 1) := ⟨i + 1, by omega⟩
    have he (k : ℕ) (hk : k ≤ n) : F k =
        (s.subrepresentation ⟨k + 1, by omega⟩).toSubmodule := by
      simp only [F, Nat.min_eq_left (Nat.succ_le_succ hk)]
    rw [he i hi.le]
    rw [he (i + 1) (by omega)] at hw
    exact aeval_mem_previous s z j (p i) (hp i hi) hw
  have h := PolynomialIsolation.aeval_prod_range_mem (A.ρ z) F p n hstep v hv
  have he : F 0 = (s.subrepresentation ⟨1, by omega⟩).toSubmodule := by
    simp only [F, Nat.min_eq_left (show 0 + 1 ≤ n + 1 by omega), Nat.zero_add]
  rw [he] at h
  exact h

end Filtration

section Support

open Geometric Induction

variable {R : Type uR} [CommRing R] {G : Type uG} [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G]
  {P Q : Subgroup G} (U M : Subgroup G) (hMU : M ≤ Subgroup.normalizer U) (hMQ : M ≤ Q)
  {n : ℕ} (s : OrderedDoubleCosets P Q (n + 1)) (η : SmoothCharacter R M)
  (A : SmoothRep.{uR, uG, uV} R P)

local notation "F" => (s.nativeSmoothJacquetSupportFiltration U M hMU hMQ η).atObject A
local notation "J" => ((fullSmoothInductionRepFunctor P ⋙
  Jacquet.Localization.functor U 1 M hMU (Jacquet.Localization.isInvariant_one U M hMU) ⋙
  η.twistFunctor).obj A)
local notation "I" => SmoothFunctions P A.representation
local notation "q" => Jacquet.Localization.mk (smoothInduced P A.representation) U 1

/-- Annihilators for the nonfirst support grades give a representative of
the transformed Jacquet class supported in the first orbit. -/
def JacquetFirstSupportPolynomialStatement (z : M) (p : ℕ → R[X]) : Prop :=
  (∀ (i : ℕ) (hi : i < n),
    aeval (((F).gradedRepresentation ⟨i + 1, by omega⟩).ρ z) (p i) = 0) →
  ∀ f : I, ∃ f' : I,
    quotientSupport P (eval P A.representation f') ⊆ s.initialOrbits ⟨1, by omega⟩ ∧
      q f' = aeval ((J).ρ z) (∏ i ∈ Finset.range n, p i) (q f)

set_option maxHeartbeats 650000 in
theorem jacquetFirstSupportPolynomial (z : M) (p : ℕ → R[X]) :
    JacquetFirstSupportPolynomialStatement U M hMU hMQ s η A z p := by
  intro hp f
  have h := aeval_tailProd_mem_first F z p hp (q f)
  obtain ⟨f', hs, hq⟩ :=
    (s.mem_nativeSmoothJacquetSupportFiltration_step U M hMU hMQ η _ A _).mp h
  refine ⟨f', ?_, hq⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hs x hx

end Support

end Langlands.Plancherel
