import Langlands.JacquetLanglands.EllipticConjugatorCompactness
import Langlands.JacquetLanglands.LocalCharacter
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.BaseChange.SupercuspidalCutoffCoefficient

/-! # Local support of supercuspidal coefficients along regular elliptic conjugacy orbits -/

noncomputable section

namespace Langlands.JacquetLanglands.EllipticCoefficient

open Filter Set _root_.Topology

section QuotientConjugation

variable {G : Type*} [Group G]

/-- Conjugating a group element by a representative of the central quotient. -/
def conjugate (q : G ⧸ Subgroup.center G) (g : G) : G :=
  Quotient.liftOn q (fun x => x⁻¹ * g * x) fun a b h => by
    let z := a⁻¹ * b
    have hz : z ∈ Subgroup.center G := QuotientGroup.eq.mp (Quotient.sound h)
    have hb : b = a * z := by simp [z]
    have hc : Commute z (a⁻¹ * g * a) := ((Subgroup.mem_center_iff.mp hz) _).symm
    calc
      a⁻¹ * g * a = z⁻¹ * (a⁻¹ * g * a) * z := by
        rw [hc.inv_left.eq]
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      _ = b⁻¹ * g * b := by rw [hb]; group

@[simp]
theorem conjugate_mk (x g : G) :
    conjugate (QuotientGroup.mk x) g = x⁻¹ * g * x := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation on the central quotient is jointly continuous. -/
theorem continuous_conjugate :
    Continuous (fun p : G × (G ⧸ Subgroup.center G) => conjugate p.2 p.1) :=
  (IsOpenQuotientMap.id.prodMap (QuotientGroup.isOpenQuotientMap_mk
    (N := Subgroup.center G))).continuous_comp_iff.mp
    ((continuous_snd.inv.mul continuous_fst).mul continuous_snd)

/-- Conjugation of an inverse group element is jointly continuous. -/
theorem continuous_conjugate_inv :
    Continuous (fun p : G × (G ⧸ Subgroup.center G) => conjugate p.2 p.1⁻¹) :=
  (IsOpenQuotientMap.id.prodMap (QuotientGroup.isOpenQuotientMap_mk
    (N := Subgroup.center G))).continuous_comp_iff.mp
    ((continuous_snd.inv.mul continuous_fst.inv).mul continuous_snd)

/-- Conjugation of a fixed element is continuous in its central quotient argument. -/
theorem continuous_conjugate_at (g : G) : Continuous (fun q => conjugate q g) :=
  (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center G)).continuous_comp_iff.mp
    ((continuous_inv.mul continuous_const).mul continuous_id)

end QuotientConjugation

open BaseChange.SupercuspidalCutoff BaseChange.PeriodicWindow

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

set_option hygiene false in
local notation "G" => GeneralLinear n F
set_option hygiene false in
local notation "Q" => G ⧸ Subgroup.center G

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
  (v : V) (ℓ : SmoothDual π)

/-- The inverse coefficient of an element conjugated by a central quotient point. -/
def orbitCoefficient (g : G) (q : Q) : ℂ :=
  ℓ.val (π (conjugate q g)⁻¹ v)

/-- Near any regular elliptic element, its inverse coefficient on conjugates has a single
compact support in the central quotient and is constant as a function of the element. -/
theorem exists_open_eq_orbitCoefficient [CharZero F]
    (hn : 0 < n) (hπ : GeneralLinear.IsSupercuspidal π)
    (γ : G) (hγ : IsRegularElliptic γ) :
    ∃ U : Set G, IsOpen U ∧ γ ∈ U ∧ ∃ C : Set Q, IsCompact C ∧
      ∀ g ∈ U, Function.support (orbitCoefficient π v ℓ g) ⊆ C ∧
        orbitCoefficient π v ℓ g = orbitCoefficient π v ℓ γ := by
  let d := detOrd γ
  let W : Set G := {g | IsRegularElliptic g} ∩ {g | detOrd g = d}
  have hW : IsOpen W := (BaseChange.isOpen_regularElliptic (F := F) n).inter
    (isLocallyConstant_detOrd.isOpen_fiber d)
  obtain ⟨K, hKc, hKo, hγK, hKW⟩ := exists_isCompact_isClopen_subset hW ⟨hγ, rfl⟩
  let f := (levelSet (detOrd (F := F) (n := n)) d).indicator (coeff π ℓ.val v)
  have hf : HasCompactSupport f := hasCompactSupport_levelSet_coeff π ℓ.val hn hπ ℓ.2 v d
  obtain ⟨R, hR, hbound⟩ := exists_isCompact_ellipticConjugators F n hn K (tsupport f)
    hKc hf (fun g hg => (hKW hg).1)
  let C : Set Q := QuotientGroup.mk '' R
  have hC : IsCompact C := hR.image QuotientGroup.continuous_mk
  have hsupp (g : G) (hg : g ∈ K) : Function.support (orbitCoefficient π v ℓ g) ⊆ C := by
    rintro q hq
    induction q using Quotient.inductionOn with
    | h x =>
      have hd : detOrd (x⁻¹ * g * x) = d := by
        rw [detOrd_mul, detOrd_mul, detOrd_inv, show detOrd g = d from (hKW hg).2]
        abel
      have hmem : x⁻¹ * g * x ∈ levelSet detOrd d := hd
      have hfnz : f (x⁻¹ * g * x) ≠ 0 := by
        change ℓ.val (π (x⁻¹ * g * x)⁻¹ v) ≠ 0 at hq
        simpa only [f, Set.indicator_of_mem hmem, coeff] using hq
      obtain ⟨a, ha⟩ := hbound g x hg (subset_tsupport _ hfnz)
      have haZ : (GeneralLinear.scalar a : G) ∈ Subgroup.center G :=
        (GeneralLinear.scalarToCenter (n := n) a).property
      refine ⟨GeneralLinear.scalar a * x, ha, ?_⟩
      change QuotientGroup.mk (GeneralLinear.scalar a * x) = QuotientGroup.mk x
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr haZ, one_mul]
  let H : G × Q → ℂ := fun p => orbitCoefficient π v ℓ p.1 p.2
  have hH : IsLocallyConstant H :=
    (isLocallyConstant_coeff π ℓ.val hπ.1.1 v).comp_continuous continuous_conjugate
  have hHγ : IsLocallyConstant (fun p : G × Q => H (γ, p.2)) :=
    hH.comp_continuous (continuous_const.prodMk continuous_snd)
  have he : ∀ᶠ g in 𝓝 γ, ∀ q ∈ C, orbitCoefficient π v ℓ g q = orbitCoefficient π v ℓ γ q := by
    refine hC.eventually_forall_of_forall_eventually (P := fun g q => H (g, q) = H (γ, q))
      (fun q _ => ?_)
    filter_upwards [((IsLocallyConstant.iff_eventually_eq H).mp hH) (γ, q),
      ((IsLocallyConstant.iff_eventually_eq _).mp hHγ) (γ, q)] with p hp hp'
    exact hp.trans hp'.symm
  obtain ⟨U, hU, hUo, hγU⟩ := mem_nhds_iff.mp he
  refine ⟨K ∩ U, hKo.2.inter hUo, ⟨hγK, hγU⟩, C, hC, fun g hg => ⟨hsupp g hg.1, ?_⟩⟩
  funext q
  by_cases hq : q ∈ C
  · exact hU hg.2 q hq
  · have hg₀ : orbitCoefficient π v ℓ g q = 0 := by
      by_contra hne
      exact hq (hsupp g hg.1 hne)
    have hγ₀ : orbitCoefficient π v ℓ γ q = 0 := by
      by_contra hne
      exact hq (hsupp γ hγK hne)
    rw [hg₀, hγ₀]

end Langlands.JacquetLanglands.EllipticCoefficient
