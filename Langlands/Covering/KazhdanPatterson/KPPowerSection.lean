import Langlands.Covering.KazhdanPatterson.KPInvariantSection
import Langlands.Covering.KazhdanPatterson.KPPolynomialPowerRoot
import Langlands.BaseChange.FiniteAlgebraUnits

/-! # Equivariant covering sections at semisimple powers -/

noncomputable section
namespace Langlands.KazhdanPatterson

open Set Filter _root_.Topology HarmonicAnalysis UnitConjugation
open NormalizedTwoCocycle.Extension (projection)
open BaseChange (unitConjugationAlgEquiv)
open _root_.Algebra Module _root_.Polynomial

attribute [local instance] trivialCoefficientAction

variable {A R F : Type*} [CommGroup A] [Ring R] [Field F] [Algebra F R] [FiniteDimensional F R]
  {n : ℕ}

/-- Inverting a polynomial root inside the finite-dimensional algebra generated
by the original element gives a polynomial correction. -/
theorem kpInversePolynomialRoot {t : Rˣ} (hn : n ≠ 0)
    (h : (kpPolynomialRoots F n t.val).Nonempty) : ∃ q : F[X], aeval t.val q ^ n * t.val = 1 := by
  obtain ⟨z, hz, he⟩ := h
  have hu : IsUnit z := (isUnit_pow_iff hn).mp (he.symm ▸ t.isUnit)
  let B := F[t.val]
  let w : B := ⟨z, hz⟩
  have : IsArtinianRing B := .of_finite F B
  have hw : IsUnit w := by
    apply IsArtinianRing.isUnit_iff_isRightRegular.mpr
    intro a b hab
    exact Subtype.ext (hu.isRegular.2 (congrArg Subtype.val hab))
  obtain ⟨v, hv⟩ := hw
  have hm : (↑v⁻¹ : B).val ∈ F[t.val] := (↑v⁻¹ : B).property
  rw [adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨q, hq⟩ := hm
  refine ⟨q, ?_⟩
  change aeval t.val q = (↑v⁻¹ : B).val at hq
  rw [hq, ← he]
  have hv' : (v.val : B).val = z := congrArg Subtype.val hv
  rw [← hv', ← Subalgebra.coe_pow, ← Subalgebra.coe_pow, ← Subalgebra.coe_mul,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, Units.inv_mul]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace R] [IsModuleTopology F R] [IsTopologicalRing R]
  {τ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection τ)}

set_option maxHeartbeats 600000 in
/-- Transport the section along `x ↦ q(x)^n x` by removing the canonical
power lift of the polynomial factor. -/
def KPInvariantSection.powerTranslate (L : KPInvariantSection τ D) (q : F[X])
    (hn : n ≠ 0) (hA : ∀ a : A, a ^ n = 1) : KPInvariantSection τ D := by
  let := D.topology
  have := D.isTopologicalGroup
  let Q : R → R := fun x => aeval x q
  let d : R → R := fun x => Q x ^ n * x
  let S := d ⁻¹' L.domain
  have hQ : Continuous Q := q.continuous_aeval
  have hd : Continuous d := (hQ.pow n).mul continuous_id
  have hc (u : Rˣ) (x : R) : Q (conjugationHomeomorph u x) = conjugationHomeomorph u (Q x) :=
    aeval_algHom_apply (unitConjugationAlgEquiv (F := F) u).toAlgHom x q
  have he (u : Rˣ) (x : R) : d (conjugationHomeomorph u x) = conjugationHomeomorph u (d x) := by
    dsimp only [d]
    rw [hc]
    exact ((map_mul (unitConjugationAlgEquiv (F := F) u) (Q x ^ n) x).trans
      (congrArg (· * conjugationHomeomorph u x)
        (map_pow (unitConjugationAlgEquiv (F := F) u) (Q x) n))).symm
  have hS (u : Rˣ) (x : R) (hx : x ∈ S) : conjugationHomeomorph u x ∈ S := by
    change d _ ∈ L.domain
    rw [he]
    exact L.stable _ _ hx
  let δ : S → L.domain := fun x => ⟨d x.val, x.property⟩
  have hδ : Continuous δ := (hd.comp continuous_subtype_val).subtype_mk _
  have hu (x : S) : IsUnit (Q x.val) := by
    have hy : IsUnit (Q x.val ^ n * x.val) := ⟨_, L.projects (δ x)⟩
    have hcomm : Commute (Q x.val) x.val := by simpa [Q] using (Commute.all q X).map (aeval x.val)
    exact (isUnit_pow_iff hn).mp (((hcomm.pow_left n).isUnit_mul_iff.mp hy).1)
  let P : S → Rˣ := fun x => (hu x).unit
  have hP : Continuous P := (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal
    (F := F) (A := R)).isEmbedding.continuous_iff.mpr (hQ.comp continuous_subtype_val)
  let f : S → τ.Extension := fun x => (kpNthPowerLift τ n (P x))⁻¹ * L.lift (δ x)
  refine ⟨S, L.clopen.preimage hd, hS, f, ((continuous_kpNthPowerLift τ D hA).comp hP).inv.mul
    (L.continuous.comp hδ), ?_, ?_⟩
  · intro x
    dsimp only [f]
    rw [map_mul, map_inv, projection_kpNthPowerLift, Units.val_mul, L.projects]
    change (↑(P x ^ n)⁻¹ : R) * (Q x.val ^ n * x.val) = _
    rw [show Q x.val ^ n = (↑(P x ^ n) : R) from (Units.val_pow_eq_pow_val (P x) n).symm,
      Units.inv_mul_cancel_left]
  · intro y x
    let u := projection τ y
    let z : S := ⟨_, hS u _ x.property⟩
    have hp : P z = u * P x * u⁻¹ := Units.ext (hc u _)
    have hz : δ z = ⟨_, L.stable u _ (δ x).property⟩ := Subtype.ext (he u _)
    change (kpNthPowerLift τ n (P z))⁻¹ * L.lift (δ z) = y * f x * y⁻¹
    dsimp only [f]
    rw [hp, hz, show u = projection τ y from rfl, kpNthPowerLift_conj τ hA, L.conjugate]
    group

variable [CharZero F] {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  [TopologicalSpace (End F M)] [IsModuleTopology F (End F M)] [IsTopologicalRing (End F M)]
  {r : ℕ} {c : ℤ}

/-- A semisimple power admits an equivariant covering section on a clopen
invariant neighborhood, including at a singular power. -/
theorem kpPowerSection (h : KPMezoAssumptionOne n r c) (hr : finrank F M ≤ r)
    (hn : (n : F) ≠ 0) (s : (End F M)ˣ) (hs : (s.val ^ n).IsSemisimple)
    (σ : CentralTwoCocycle (End F M)ˣ A) (E : LocalSplitData (projection σ))
    (hA : ∀ a : A, a ^ n = 1) : ∃ L : KPInvariantSection σ E, s.val ^ n ∈ L.domain := by
  have : IsSemisimpleRing (End F M) := IsSemisimpleRing.moduleEnd F M
  have hn' : n ≠ 0 := by exact_mod_cast hn
  have ht : (kpPolynomialRoots F n (s ^ n).val).Nonempty := by
    rw [Units.val_pow_eq_pow_val]
    exact kpPolynomialRoots_nonempty h hr s.val hs
  obtain ⟨q, hq⟩ := kpInversePolynomialRoot hn' ht
  rw [Units.val_pow_eq_pow_val] at hq
  obtain ⟨L, hL⟩ := kpInvariantSection_one F σ E hn hA
  refine ⟨L.powerTranslate q hn' hA, ?_⟩
  change aeval (s.val ^ n) q ^ n * s.val ^ n ∈ L.domain
  rwa [hq]

end Langlands.KazhdanPatterson
