import Langlands.Endoscopy.Global.TargetChange

/-! # Rational conjugacy and representative independence on joint tests -/

noncomputable section

open MeasureTheory
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Stabilization.Geometric Langlands.QuotientIntegration

namespace Langlands.Endoscopy.Global.InfiniteData

variable {F : Type} [Field F] [NumberField F] {A B B' : InfiniteData F}

attribute [local instance] Component.pointTopology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Conjugacy inside each component by local rational points. -/
def Conjugate (p q : A.Index) : Prop := ∀ w, LocalTestData.Conjugate (p w) (q w)

theorem weight_conj {p q : A.Index} (e : Conjugate p q) : weight q = weight p := by
  apply Finset.prod_congr rfl
  intro w _
  generalize hs : p w = s
  generalize ht : q w = t
  have he := e w
  rw [hs, ht] at he
  obtain ⟨u, rfl, x, hx⟩ := he
  have hd := weylDiscriminant_conj ((A w).C s.1).reductive x⁻¹ s.2.val
  rw [inv_inv, hx] at hd
  have hu : Units.mk0 _ (weylDiscriminant_ne_zero ((A w).C s.1).reductive u.val) =
      Units.mk0 _ (weylDiscriminant_ne_zero ((A w).C s.1).reductive s.2.val) := Units.ext hd
  simp only [LocalTestData.weight, hu]

variable {a : ∀ w, (A w).OrbitalInputs} (h : Integrals a)

theorem Integrals.classical_conj {p q : A.Index} (e : Conjugate p q) :
    h.classical q = h.classical p := by
  choose t ht hx using e
  choose x hx using hx
  let r : A.Index := fun w => ⟨(p w).1, t w⟩
  have hr : r = q := funext ht
  rw [← hr]
  have localChange := fun w => (a w).coherent (p w).1 (p w).2 (t w) 1 (x w)
    (fun _ => Commute.one_left _) (by rw [one_mul, hx])
  choose φ hp hφ using localChange
  let Φ : Cosets p ≃ᵐ Cosets r := MeasurableEquiv.piCongrRight φ
  have hΦ : MeasurePreserving Φ (quotient a p) (quotient a r) := by
    let ν := fun w => (a w).measures.quotient (r w).1 (r w).2
    have : ∀ w, SigmaFinite (ν w) := fun w => h.sigmaFinite w (r w)
    exact measurePreserving_pi (fun w => (a w).measures.quotient (p w).1 (p w).2) ν
      (f := fun w => φ w) hp
  ext f
  change (∫ y, restrictOrbit r f y ∂quotient a r) = ∫ y, restrictOrbit p f y ∂quotient a p
  rw [← hΦ.integral_comp' (restrictOrbit r f)]
  congr 1
  funext y
  apply congrArg (f (fun w => (p w).1)).val
  funext w
  change ((A w).ordinary (p w).1).orbitFunction (t w).val id (φ w (y w)) =
    ((A w).ordinary (p w).1).orbitFunction (p w).2.val id (y w)
  generalize y w = z
  induction z using Quotient.inductionOn with
  | h g =>
    rw [hφ]
    change ((x w)⁻¹ * g)⁻¹ * (t w).val * ((x w)⁻¹ * g) = g⁻¹ * (p w).2.val * g
    rw [← hx]
    group

theorem Integrals.orbital_conj {p q : A.Index} (e : Conjugate p q) : h.orbital q = h.orbital p := by
  unfold Integrals.orbital
  rw [weight_conj e, h.classical_conj e]

variable {L : ∀ w, LocalLocus (A w) (B w)} (d : ∀ w, (L w).Factors)
  (b : ∀ w, (B w).StableInputs) (k : Integrals (fun w => (b w).toOrbitalInputs))
  (R S : ∀ w q, (L w).Classes q)

theorem sources_cover (q : regular L) {p : A.Index} (hp : p ∈ sources R q) :
    ∃ r ∈ sources S q, Conjugate r p := by
  choose r hr he using fun w => (S w (localRow q w)).covers _
    ((R w (localRow q w)).in_image _ (Fintype.mem_piFinset.mp hp w))
  exact ⟨r, Fintype.mem_piFinset.mpr hr, he⟩

theorem sources_unique (q : regular L) {p r : A.Index} (hp : p ∈ sources R q)
    (hr : r ∈ sources R q) (e : Conjugate p r) : p = r := by
  funext w
  exact (R w (localRow q w)).unique _ (Fintype.mem_piFinset.mp hp w) _
    (Fintype.mem_piFinset.mp hr w) (e w)

/-- The joint row does not depend on the local transversals. -/
theorem row_independent (q : regular L) :
    (matching d h b k R).row q = (matching d h b k S).row q := by
  rw [row_eq_sum, row_eq_sum]
  choose r hr he using fun p hp => sources_cover R S q (p := p) hp
  apply Finset.sum_bij r hr
  · intro p hp t ht e
    apply sources_unique R q hp ht
    have hp' := he p hp
    rw [e] at hp'
    exact fun w => (hp' w).symm.trans (he t ht w)
  · intro t ht
    obtain ⟨p, hp, hpt⟩ := sources_cover S R q ht
    exact ⟨p, hp, sources_unique S q (hr p hp) ht (fun w => (he p hp w).trans (hpt w))⟩
  · intro p hp
    have hf : factor d q p = factor d q (r p hp) := Finset.prod_congr rfl fun w _ =>
      (d w).invariant _ _ _ (he p hp w).symm
    rw [hf, h.orbital_conj (he p hp)]

variable {L' : ∀ w, LocalLocus (A w) (B' w)}

/-- Joint comparison with arbitrary choices of rational representatives. -/
theorem match_of_comparison_ne_zero (d' : ∀ w, (L' w).Factors)
    (j : ∀ w, (L' w).regular → (L w).regular) (c : ∀ w, (L' w).regular → ℂ)
    (hΔ : ∀ w q p, (d' w).Δ q p = c w q * (d w).Δ (j w q) p)
    (hc : ∀ w q, c w q ≠ 0) (b' : ∀ w, (B' w).StableInputs)
    (k' : Integrals (fun w => (b' w).toOrbitalInputs)) (R' : ∀ w q, (L' w).Classes q)
    {f : A.Test} {g : B.Test} {g' : B'.Test}
    (hg : ∀ q : regular L', stable b' k' q.val g' = scalar c q * stable b k (regularMap j q).val g)
    (hm : ∀ q : regular L, stable b k q.val g = (matching d h b k R).row q f) :
    ∀ q : regular L', stable b' k' q.val g' = (matching d' h b' k' R').row q f := by
  let R₀ := transportClasses d d' j c hΔ hc R
  intro q
  rw [row_independent h d' b' k' R' R₀ q]
  exact match_of_comparison d d' j c hΔ h b k b' k' R R₀ (fun _ _ => rfl) hg hm q

end Langlands.Endoscopy.Global.InfiniteData
