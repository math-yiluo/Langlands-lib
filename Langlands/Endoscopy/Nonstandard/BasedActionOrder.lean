import Langlands.Endoscopy.Nonstandard.PairedRootData
import Langlands.GroupScheme.Torus.FundamentalWeightGaloisRootSpan

/-! # Order of a faithful based action on a simply connected root datum -/

namespace Langlands.Endoscopy.Nonstandard

variable {D : BasedDatum}

/-- An automorphism preserving the simple roots permutes them. -/
theorem mem_simple_iff_of_image_eq {a : D.datum.Aut}
    (h : a.indexEquiv '' D.simple = D.simple) (i : D.I) :
    i ∈ D.base.support ↔ a.indexEquiv i ∈ D.base.support := by
  have hi : a.indexEquiv i ∈ a.indexEquiv '' D.simple ↔ i ∈ D.simple :=
    a.indexEquiv.injective.mem_set_image
  rw [h] at hi
  exact hi.symm

/-- If the coroots span the cocharacters, a finite group acting faithfully on the
root datum by automorphisms preserving the simple roots has order at most the
factorial of the rank. -/
theorem card_le_factorial_of_based (hspan : D.datum.corootSpan ℤ = ⊤)
    {Γ : Type*} [Group Γ] [Finite Γ] (σ : Γ →* D.datum.Aut) (hσ : Function.Injective σ)
    (hb : ∀ g, (σ g).indexEquiv '' D.simple = D.simple) :
    Nat.card Γ ≤ (Module.finrank ℤ D.X).factorial := by
  let f : Γ → Equiv.Perm D.base.support := fun g =>
    (σ g).indexEquiv.subtypeEquiv (mem_simple_iff_of_image_eq (hb g))
  have hf : Function.Injective f := by
    intro g g' hgg'
    apply hσ
    apply RootPairing.Equiv.weightHom_injective D.datum
    change (σ g).weightEquiv = (σ g').weightEquiv
    refine (Langlands.RootDatum.fundamentalWeightBasis D.datum D.base hspan).ext' fun v => ?_
    rw [Langlands.RootDatum.fundamentalWeightBasis_aut D.datum D.base hspan (σ g)
        (mem_simple_iff_of_image_eq (hb g)),
      Langlands.RootDatum.fundamentalWeightBasis_aut D.datum D.base hspan (σ g')
        (mem_simple_iff_of_image_eq (hb g'))]
    exact congrArg _ (Equiv.congr_fun hgg' v)
  calc Nat.card Γ ≤ Nat.card (Equiv.Perm D.base.support) := Nat.card_le_card_of_injective f hf
    _ = (Nat.card D.base.support).factorial := Nat.card_perm
    _ = (Module.finrank ℤ D.X).factorial := by
      rw [Module.finrank_eq_nat_card_basis
        (Langlands.RootDatum.fundamentalWeightBasis D.datum D.base hspan)]

/-- Under the same hypotheses, a prime larger than the factorial of an upper bound
for the rank does not divide the order of the group. -/
theorem not_dvd_card_of_based (hspan : D.datum.corootSpan ℤ = ⊤)
    {Γ : Type*} [Group Γ] [Finite Γ] (σ : Γ →* D.datum.Aut) (hσ : Function.Injective σ)
    (hb : ∀ g, (σ g).indexEquiv '' D.simple = D.simple) {n p : ℕ}
    (hn : Module.finrank ℤ D.X ≤ n) (hp : n.factorial < p) :
    ¬ p ∣ Nat.card Γ := by
  intro hdvd
  have hpos : 0 < Nat.card Γ := Nat.card_pos
  have h1 := Nat.le_of_dvd hpos hdvd
  have h2 := card_le_factorial_of_based hspan σ hσ hb
  have h3 := Nat.factorial_le hn
  omega

end Langlands.Endoscopy.Nonstandard
