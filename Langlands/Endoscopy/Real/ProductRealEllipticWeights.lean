import Langlands.Endoscopy.Real.ProductRealEllipticParameter

/-! # Ordered weights of the stable elliptic section in a product chamber -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open Parameter Weil.Archimedean CM
open EvenOrthogonal (Half)

universe u
variable {s : Shape} {m : ℕ} {k : s.I → ℕ} {D : RealData.{u} s} {x : RealSum}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {f : EllipticLift m χ}
  {α : LRep .archimedean RealWeil (2 * (s.NS / 2))} {β : LRep .archimedean RealWeil s.NO}

namespace Chamber

/-- The unsigned exponent in increasing order, before any real Weyl transport. -/
def ordered (C : Chamber s k) (i : Index s) : ℤ := C.weight i

theorem ordered_spectrum (C : Chamber s k) (hx : Discrete D x k) : SignedSpectrum x C.ordered := by
  simpa only [show C.exponent (1, fun _ => false) = C.ordered from rfl] using
    C.signedSpectrum hx (1, fun _ => false)

theorem ordered_eq (C : Chamber s k) (hx : Discrete D x k) {e : Index s → ℤ}
    (he : SignedSpectrum x e) (hm : StrictMono (Int.natAbs ∘ e)) (hp : ∀ i, 0 ≤ e i) :
    C.ordered = e := by
  have h := (C.weight.strictMono.range_inj_of_wellFoundedLT hm).mp (C.range_eq hx he)
  funext i
  rw [ordered, congrFun h i, Function.comp_apply, Int.natCast_natAbs, abs_of_nonneg (hp i)]

end Chamber

namespace TorusCocycle

variable (hn : s.NO = 2 * (m + 1)) {l : Fin m → ℕ}

theorem stableExponent_strictMono (ha : StrictAnti l) (hp : ∀ i, 0 < l i) :
    StrictMono (Int.natAbs ∘ stableExponent (chamberOrder hn) l) := by
  intro i j hij
  obtain ⟨i,rfl⟩ := (chamberOrder hn).surjective i
  obtain ⟨j,rfl⟩ := (chamberOrder hn).surjective j
  change torusRho m i < torusRho m j at hij
  simp only [Function.comp_apply, stableExponent, Equiv.symm_apply_apply, Int.natAbs_natCast]
  cases i <;> cases j <;> simp only [torusRho, stableWeight] at hij ⊢
  · omega
  · exact hp _
  · omega
  · exact ha (by omega)

variable (hβ : IsOrthogonalImage φ.toFull β)
  (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
  (hfin : Finite φ.dualCentralizer) (hs : φ.Stable) (hx : Discrete D x k)
  (ha : AngularFactors s x α β)

include hx ha in
theorem ordered_iff_torus (hl : StrictAnti l) (hp : ∀ i, 0 < l i) :
    hx.chamber.ordered = stableExponent (chamberOrder hβ.degree) l ↔ HasRealTorus φ.toFull l := by
  rw [← stable_spectrum_iff (chamberOrder hβ.degree) hβ hx ha]
  refine ⟨fun h => h ▸ hx.chamber.ordered_spectrum hx, fun he => ?_⟩
  exact hx.chamber.ordered_eq hx he (stableExponent_strictMono hβ.degree hl hp)
    (fun _ => Int.natCast_nonneg _)

include hφ hfin hs hx ha in
theorem unique_spectrum : ∃! l : Fin m → ℕ, StrictAnti l ∧ (∀ i, 0 < l i) ∧
    SignedSpectrum x (stableExponent (chamberOrder hβ.degree) l) := by
  simp only [stable_spectrum_iff (chamberOrder hβ.degree) hβ hx ha]
  exact stable_weights hφ hfin hs

include hφ hfin hs hx ha in
theorem ordered_section : ∃! l : Fin m → ℕ, StrictAnti l ∧ (∀ i, 0 < l i) ∧
    HasRealTorus φ.toFull l ∧ hx.chamber.ordered = stableExponent (chamberOrder hβ.degree) l ∧
    (ofWeights hx.chamber.ordered).elliptic (chamberOrder hβ.degree) = shiftedSection l ∧
    ∀ f : EllipticLift m χ, ∀ hf : IsEllipticLift f,
      (ofWeights hx.chamber.ordered).composed hβ.degree hf = hf.sectionOf l := by
  obtain ⟨l,⟨hl,hp,ht⟩,hu⟩ := stable_weights hφ hfin hs
  have he := (ordered_iff_torus hβ hx ha hl hp).mpr ht
  refine ⟨l,⟨hl,hp,ht,he,?_,?_⟩,fun j hj => hu j ⟨hj.1,hj.2.1,hj.2.2.1⟩⟩
  · rw [he, elliptic_shifted hβ.degree hl hp]
  · intro f hf
    rw [he, composed_ofWeights hβ.degree hf hl hp]

include hφ hfin hs hx ha in
theorem factors_iff_unique (c : TorusCocycle s) (hf : IsEllipticLift f) :
    c.Factors hβ.degree f φ ↔ ∃! e : Index s → ℤ, c.Cohomologous (ofWeights e) ∧ SignedSpectrum x e := by
  rw [c.factors_iff_spectrum hf hβ hφ hfin hs hx ha]
  refine ⟨?_,ExistsUnique.exists⟩
  rintro ⟨e,he,hx'⟩
  refine ⟨e,⟨he,hx'⟩,fun j hj => torusBase_injective ?_⟩
  exact ((c.cohomologous_ofWeights j).mp hj.1).symm.trans ((c.cohomologous_ofWeights e).mp he)

include hφ hfin hs hx ha in
theorem factors_ofWeights_iff (e : Index s → ℤ) (hf : IsEllipticLift f) :
    (ofWeights e).Factors hβ.degree f φ ↔ SignedSpectrum x e := by
  rw [(ofWeights e).factors_iff_spectrum hf hβ hφ hfin hs hx ha]
  refine ⟨?_,fun he => ⟨_,(cohomologous_iff _ _).mpr rfl,he⟩⟩
  rintro ⟨j,hj,hj'⟩
  rw [cohomologous_ofWeights, character_ofWeights] at hj
  rw [torusBase_injective hj]
  exact hj'

include hφ hfin hs hx ha in
theorem factors_move (p : Move s) (hf : IsEllipticLift f) :
    (ofWeights (hx.chamber.exponent p)).Factors hβ.degree f φ :=
  (factors_ofWeights_iff hβ hφ hfin hs hx ha _ hf).mpr (hx.chamber.signedSpectrum hx p)

end TorusCocycle
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
