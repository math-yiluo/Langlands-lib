import Langlands.Ngo.Counting.RationalLatticeTrace
import Langlands.Ngo.Counting.ExtensionMassProof
import Langlands.Ngo.Counting.PointCharacterProof
import Langlands.Ngo.Counting.FiniteQuotientComparisonProof
import Langlands.Ngo.Counting.LatticeChoiceProof
import Langlands.Ngo.Counting.DegreeLatticeProof
import Langlands.Ngo.Counting.FiniteTypeLatticeProof

/-! # Rational torsor masses and character traces in all positive degrees -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor Langlands.GroupTheory
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology

universe u v

namespace RationalLatticeTrace

/-- Replacing both Frobenius maps by equal maps transports finiteness and
preserves the mass, including its fixed kernel factor. -/
private theorem changeFrobenius {P M B : Type u} [CommGroup P] [MulAction P M] [Group B]
    (c : P →* B) (σ σ' : P ≃* P) (τ τ' : M ≃ M)
    (he : ∀ p x, τ (p • x) = σ p • τ x) (he' : ∀ p x, τ' (p • x) = σ' p • τ' x)
    (hσ : σ' = σ) (hτ : τ' = τ) (hf : IsFinite (TwistedGroupoid σ' τ' he')) :
    ∃ h : IsFinite (TwistedGroupoid σ τ he),
      ∀ (K : Type v) [Field K] (ψ : P →* Kˣ) (hψ : ∀ p, ψ (σ p) = ψ p),
        (Nat.card (FixedKernel c σ') : K) *
            weightedCard hf (twistWeight σ' τ' he' ψ (by rw [hσ]; exact hψ)) =
          (Nat.card (FixedKernel c σ) : K) * weightedCard h (twistWeight σ τ he ψ hψ) := by
  subst σ' τ'
  exact ⟨hf, fun _ _ _ _ => rfl⟩

private theorem weight_ext {C : Type*} [Category* C] {K : Type*} {w w' : Weight C K}
    (h : ∀ x, w.val x = w'.val x) : w = w' := by
  cases w
  cases w'
  congr
  exact funext h

/-- Invariance kills the change of twist. Pullback from coinvariants is
injective, so the descended character still has finite order. -/
private theorem descend {P D : Type*} [CommGroup P] [CommGroup D] (σ : MulAut P)
    (ψ : P →* D) (hψ : ∀ p, ψ (σ p) = ψ p) (ho : IsOfFinOrder ψ) :
    ∃ ξ : TwistCoinvariants σ →* D, IsOfFinOrder ξ ∧ ξ.comp (twistClass σ) = ψ := by
  have hk : (twistChange σ).range ≤ ψ.ker := by
    rintro _ ⟨p, rfl⟩
    change ψ (p * (σ p)⁻¹) = 1
    rw [map_mul, map_inv, hψ, mul_inv_cancel]
  have hs : Function.Surjective (twistClass σ) := QuotientGroup.mk'_surjective _
  have hi : Function.Injective (MonoidHom.compHom' (P := D) (twistClass σ)) :=
    fun _ _ => (MonoidHom.cancel_right hs).mp
  exact ⟨QuotientGroup.lift _ ψ hk, hi.isOfFinOrder_iff.mp ho, rfl⟩

/-- Each presentation computes the prescribed positive-degree masses. -/
private theorem traces (k : Type u) [Field k] [Finite k]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
    [Group.FG (componentGroup k G)] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (a : SchemeAction G.toGrp X) (ha : HasQuasiCompactGeometricStabilizers k G a)
    {K : Type v} [Field K] (ψ : geometricPoints k G →* Kˣ)
    (hψ : ∀ p, ψ (geometricFrobeniusOnPoints k G.toGrp p) = ψ p)
    (hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n)) (t : ℕ → K)
    (ht : ∀ n (hn : 0 < n), t n = degreeMass k G a ψ hψ n (hf n hn)) :
    HasRationalLatticeTraces k G a ψ t := by
  intro L Q _ _ q Y _ _ π hq hπ hk ℓ _ _ _ _ _ eK d σ desc
  have hL : ∀ g ∈ L.points, ψ g = 1 := fun _ hg => MonoidHom.mem_ker.mp (hk hg)
  constructor
  · intro _
    obtain ⟨b, _, hb, H⟩ := degreeLattice.{u,v} ℓ k G Q L q hq X Y a π ha hπ
    obtain ⟨ξ, hinv, hval, F, hF, htr⟩ := H K eK ψ hψ hL
    exact ⟨b, ξ, ⟨hb, hinv, hval⟩, F, hF, fun n hn => (ht n hn).trans (htr n hn)⟩
  · intro D hD hloc
    obtain ⟨b, _, hb, H, -⟩ := finiteTypeLattice.{u,v} ℓ k D hD hloc G Q L q hq X Y a π ha hπ
    obtain ⟨ξ, hinv, hval, F, hF, htr⟩ := H K eK ψ hψ hL
    exact ⟨b, ξ, ⟨hb, hinv, hval⟩, F, hF, fun n hn => (ht n hn).trans (htr n hn)⟩

end RationalLatticeTrace

open RationalLatticeTrace

/-- For every finite-order component lift, the normalized rational masses
form the single trace sequence of all compatible lattice presentations. -/
theorem rationalLatticeTrace : RationalLatticeTraceStatement.{u,v} := by
  intro k _ _ G _ _ X _ a ha L Y _ _ π hπ c H hL
  let := geometricAction k G a
  let σ := geometricFrobeniusOnPoints k G.toGrp
  obtain ⟨Q, q, hQ, hqc, hq⟩ := latticeGroupExistence k G L hL
  have hl : HasFiniteTypeLatticeQuotients k G a :=
    ⟨L, Q, q, Y, π, hQ, hqc, hq, inferInstance, inferInstance, hπ⟩
  obtain ⟨hf, -⟩ := finiteQuotientComparison.{u,v} k G G X X a a ha hl ha hl
  obtain ⟨hS, hfirst⟩ := changeFrobenius.{u,v} c σ _ _ _ (geometricAction_frobenius k G a)
    (degreeAction k G a 1) (pow_one σ) (pow_one _) (hf 1 Nat.one_pos)
  obtain ⟨hs, s, e, cl, he, -, hcl⟩ := quotientTwists k G X ha
  obtain ⟨_, hfin, hchar⟩ := pointCharacter.{u,v} k G
  refine ⟨hS.of_equivalence e, hs, cl, fun A => ⟨⟨s A⟩, hcl A⟩, hfin, ?_⟩
  intro K _ _ κ
  obtain ⟨χ₀, hlift, hord, -⟩ := ((hchar Kˣ).1 κ).1
  refine ⟨⟨χ₀, hlift, hord⟩, ?_⟩
  intro χ hχ ho ψ
  have hψ : ∀ p, ψ (σ p) = ψ p := hχ.1
  constructor
  · obtain ⟨ξ, hξ, hcomp⟩ := descend σ ψ hψ ((MonoidHom.compHom' c).isOfFinOrder ho)
    let κtor := ξ.comp (CommGroup.torsion (TwistCoinvariants σ)).subtype
    obtain ⟨L', hp, hi, -, ⟨Q', q', h1, h2, h3⟩, Y', π', r, hrest⟩ :=
      (latticeChoice k G L X Y a π ha hπ hL Kˣ κtor).2 ξ hξ (fun _ => rfl)
    rw [hcomp] at hp
    exact ⟨L', Q', q', Y', π', r, hp, hi, h1, h2, h3, hrest⟩
  let t : ℕ → K := fun n => if hn : 0 < n then degreeMass k G a ψ hψ n (hf n hn) else 0
  have ht (n : ℕ) (hn : 0 < n) : t n = degreeMass k G a ψ hψ n (hf n hn) := dite_eq_left hn
  refine ⟨t, ?_, ?_, traces k G X a ha ψ hψ hf t ht⟩
  · let w := twistWeight σ (pointFrobenius k X) (geometricAction_frobenius k G a) ψ hψ
    have hw : torsorWeight k G cl κ = w.pullback e.functor := by
      apply weight_ext
      intro A
      obtain ⟨z, hz, hc⟩ := hcl A (s A)
      change (κ (cl.val A) : K) = (χ (c (e.functor.obj A).back.twist) : K)
      rw [hc, (he A).2, ← hz, hχ.2 z]
    obtain ⟨j, -⟩ := (neutralPoint k G).2.2.2.2.2
    rw [hw, weightedCard_pullback, Nat.card_congr j, ht 1 Nat.one_pos]
    exact hfirst K ψ hψ
  · intro E _ _ _ m
    rw [ht _ Module.finrank_pos]
    exact extensionMass k G X a ha K ψ hψ E (hf _ Module.finrank_pos) m

end Langlands.Ngo.Counting
