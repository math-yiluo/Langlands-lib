import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPRankTwoProjectedClassPeriod

noncomputable section
open MeasureTheory Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open private quotient_eq_iff from Langlands.Covering.KazhdanPatterson.KPRankTwoRationalClassKernel

variable {A G H : Type*} [Group A] [Group G] [Group H] (p : G →* H)
    (hs : Function.Surjective p)

/-- Conjugate an element upstairs by a lift of the given element downstairs. -/
def liftedConjugate (x : G) (g : H) : G :=
  let a := Function.surjInv hs g
  a⁻¹ * x * a

theorem projection_liftedConjugate (x : G) (g : H) :
    p (liftedConjugate p hs x g) = g⁻¹ * p x * g := by
  simp only [liftedConjugate, map_mul, map_inv, Function.surjInv_eq]

variable {p} (hz : p.ker ≤ Subgroup.center G)
include hz

theorem liftedConjugate_mk (x a : G) : liftedConjugate p hs x (p a) = a⁻¹ * x * a := by
  let y := Function.surjInv hs (p a)
  have hy : y * a⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    exact mul_inv_eq_one.mpr (Function.surjInv_eq hs _)
  have h := Subgroup.mem_center_iff.mp (hz hy) x
  change y⁻¹ * x * y = _
  calc
    _ = y⁻¹ * (x * (y * a⁻¹)) * a := by group
    _ = _ := by rw [h]; group

theorem liftedConjugate_mul (x a : G) (g : H) :
    liftedConjugate p hs x (p a * g) = liftedConjugate p hs (a⁻¹ * x * a) g := by
  obtain ⟨b,rfl⟩ := hs g
  rw [← map_mul,liftedConjugate_mk hs hz,liftedConjugate_mk hs hz,mul_inv_rev]
  simp only [mul_assoc]

theorem continuous_liftedConjugate [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] (ho : IsOpenQuotientMap p) (x : G) :
    Continuous (liftedConjugate p hs x) := by
  rw [ho.isQuotientMap.continuous_iff]
  exact ((continuous_inv.mul continuous_const).mul continuous_id).congr
    (fun g => (liftedConjugate_mk hs hz x g).symm)

variable {Δ : Subgroup H} {σ : A →* G} {ι : A →* H}
    (hi : Function.Injective ι) (hΔ : ι.range = Δ) (hp : ∀ a, p (σ a) = ι a)
    (Z : Subgroup H) (δ : A) (hZ : ∀ g, g ∈ Z ↔ g⁻¹ * ι δ * g = ι δ)
include hi hΔ hp hZ

theorem liftedConjugate_rational_mul (a : H) (ha : a ∈ Δ ⊓ Z) (g : H) :
    liftedConjugate p hs (σ δ) (a * g) = liftedConjugate p hs (σ δ) g := by
  obtain ⟨b,rfl⟩ : a ∈ ι.range := hΔ.symm ▸ ha.1
  have hb : b⁻¹ * δ * b = δ := hi (by rw [map_mul,map_mul,map_inv]; exact (hZ _).mp ha.2)
  rw [← hp, liftedConjugate_mul hs hz, ← map_inv, ← map_mul, ← map_mul, hb]

/-- Unfold a projected class along the rational stabilizer. The function being
periodized may transform nontrivially under the full centralizer. -/
theorem projectedClassKernel_eq_periodization (u : G → ℂ) :
    projectedClassKernel Δ p hs σ u (ConjClasses.mk δ) =
      LeftCosetSpace.periodization (Δ ⊓ Z) Δ (u ∘ liftedConjugate p hs (σ δ)) := by
  let B := {x : A // ConjClasses.mk x = ConjClasses.mk δ}
  let L := (Δ ⊓ Z : Subgroup H).subgroupOf Δ
  have hex (x : B) : ∃ k : Δ, k.val⁻¹ * ι δ * k.val = ι x.val := by
    obtain ⟨a,ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp x.property.symm)
    refine ⟨⟨ι a⁻¹, hΔ ▸ (show ι a⁻¹ ∈ ι.range from ⟨_,rfl⟩)⟩,?_⟩
    change (ι a⁻¹)⁻¹ * ι δ * ι a⁻¹ = _
    rw [← ha, map_mul, map_mul, map_inv, inv_inv]
  choose k hk using hex
  let j := fun x => LeftCosetSpace.mk L (k x)
  have hj : Function.Bijective j := by
    constructor
    · intro x y he
      have h := (quotient_eq_iff Z (ι δ) hZ (k x) (k y)).mp he
      rw [hk,hk] at h
      exact Subtype.ext (hi h)
    · intro c
      obtain ⟨a,ha⟩ := show c.out.val ∈ ι.range from hΔ.symm ▸ c.out.property
      let x : B := ⟨a⁻¹ * δ * a, (ConjClasses.mk_eq_mk_iff_isConj.mpr
        (isConj_iff.mpr ⟨a⁻¹,by rw [inv_inv]⟩)).symm⟩
      refine ⟨x, Eq.trans ((quotient_eq_iff Z (ι δ) hZ (k x) c.out).mpr ?_) (Quotient.out_eq c)⟩
      rw [hk, ← ha]
      exact by simp only [x, map_mul, map_inv]
  funext q
  let e : B ≃ EisensteinConstantTerm.AmbientCosets Δ (Δ ⊓ Z) := Equiv.ofBijective j hj
  unfold projectedClassKernel LeftCosetSpace.periodization
  rw [← e.tsum_eq]
  apply tsum_congr
  intro x
  have hm : LeftCosetSpace.mk L (k x) = LeftCosetSpace.mk L (e x).out := (Quotient.out_eq (e x)).symm
  have h := (quotient_eq_iff Z (ι δ) hZ _ _).mp hm
  obtain ⟨a,ha⟩ := show (e x).out.val ∈ ι.range from hΔ.symm ▸ (e x).out.property
  have hx : x.val = a⁻¹ * δ * a := hi (by rw [hk x] at h; rw [map_mul,map_mul,map_inv,ha]; exact h)
  dsimp only [Function.comp_apply]
  rw [← ha, ← hp, liftedConjugate_mul hs hz, hx, map_mul, map_mul, map_inv]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
