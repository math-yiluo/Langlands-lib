import Langlands.Endoscopy.Tempered.WeylTwistStatement
import Langlands.Representation.Induction.Equivalences
import Langlands.Representation.Twist.SmoothPartDefinitions
import Langlands.Representation.CentralWindowCoefficientTrace

/-! # Character factors in a continued Weyl integral -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Induction GenericIntertwining WeylKernel
universe g v u

namespace WeylKernel
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {Z : Type u} [AddCommGroup Z] [Module ℂ Z]
    {P : Subgroup G} (δ : SmoothCharacter ℂ P)
    {σ : Representation ℂ P V} {τ : Representation ℂ P Z}
    {χ : G →* ℂˣ} {e : V ≃ₗ[ℂ] Z}

private theorem lift_twist
    (hχ : IsOpen (χ.ker : Set G))
    (he : ∀ (p : P) v, (χ p.val : ℂ) • e (σ p v) = τ p (e v)) :
    ∃ E : (twist χ (normalizedSmoothInduced P δ σ)).Equiv (normalizedSmoothInduced P δ τ),
      ∀ (f : Sections P δ σ) (g : G), (E f).val.val g = (χ g : ℂ) • e (f.val.val g) := by
  let e' : (twist (χ.comp P.subtype) (twist δ.toMonoidHom σ)).Equiv
      (twist δ.toMonoidHom τ) := by
    refine .mk e ?_
    intro p
    ext v
    change e ((χ p.val : ℂ) • (δ.toMonoidHom p : ℂ) • σ p v) =
      (δ.toMonoidHom p : ℂ) • τ p (e v)
    rw [map_smul, map_smul, smul_comm, he]
  refine ⟨(smoothInductionTwistEquiv P ⟨χ, hχ⟩ (twist δ.toMonoidHom σ)).trans
    (smoothInducedEquiv P e'), ?_⟩
  intro f g
  exact map_smul e (χ g : ℂ) (f.val.val g)

private theorem pull_dual (hχ : IsOpen (χ.ker : Set G))
    (he : ∀ (p : P) v, (χ p.val : ℂ) • e (σ p v) = τ p (e v))
    (ℓ : SmoothDual τ) : ∃ L : SmoothDual σ, ∀ v, L.val v = ℓ.val (e v) := by
  let t : (twist (χ.comp P.subtype) σ).Equiv τ := by
    refine .mk e ?_
    intro p
    ext v
    change e ((χ p.val : ℂ) • σ p v) = τ p (e v)
    rw [map_smul, he]
  have ho : IsOpen ((χ.comp P.subtype).ker : Set P) := hχ.preimage continuous_subtype_val
  exact ⟨smoothContragredientTwistEquiv (χ.comp P.subtype) σ ho
    (contragredientMap t.toIntertwiningMap ℓ), fun _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem continuation {w : G} (D : WeylKernel w) {a b : ℂ → ℂ} (s : ℂ)
    (ha : AnalyticOnNhd ℂ a D.domain) (hb : AnalyticOnNhd ℂ b D.domain)
    (heq : ∀ z ∈ D.chamber, b z = s * a z) : b 0 = s * a 0 := by
  obtain ⟨z, hz⟩ := D.nonempty
  have hs : AnalyticOnNhd ℂ (fun z => s * a z) D.domain := fun z h =>
    analyticAt_const.mul (ha z h)
  exact hb.eqOn_of_preconnected_of_eventuallyEq hs D.connected (D.inside hz)
    (Filter.eventually_of_mem (D.chamber_open.mem_nhds hz) heq) D.zero

end WeylKernel

theorem weylTwist : WeylTwistStatement.{g,v,u} := by
  intro G _ _ _ _ _ _ V _ _ Z _ _ P δ σ τ χ e hP hτ hχ he
  obtain ⟨E, hE⟩ := lift_twist δ hχ he
  refine ⟨E, hE, ?_⟩
  intro w D A B hN hA hB f g
  let := D.meas
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  apply Langlands.Representation.eq_of_forall_smoothDual_apply_eq τ hτ
  intro ℓ
  obtain ⟨L, hL⟩ := pull_dual hχ he ℓ
  obtain ⟨a, ha, ha₀, hI⟩ := hA f g L
  obtain ⟨b, hb, hb₀, hJ⟩ := hB (E f) g ℓ
  let s := (χ w⁻¹ : ℂ) * (χ g : ℂ)
  have hba : b 0 = s * a 0 := by
    refine continuation D s ha hb ?_
    intro z hz
    obtain ⟨I, hi, -, hi'⟩ := hI z hz
    obtain ⟨J, hj, -, hj'⟩ := hJ z hz
    have hji : J = fun y => s * I y := by
      funext y
      obtain ⟨n, rfl⟩ := Quotient.exists_rep y
      have hn : χ n.val = 1 := hN n.property
      rw [hj, hi, hE, hL, map_smul, smul_eq_mul, map_mul, map_mul, hn,
        mul_one, Units.val_mul]
      dsimp only [s]
      ring
    rw [hj', hi', hji, integral_const_mul]
    ring
  rw [← hb₀, hba, ha₀, hL, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact mul_assoc _ _ _

end Langlands.Endoscopy.Tempered
