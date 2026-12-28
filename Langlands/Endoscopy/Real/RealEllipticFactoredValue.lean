import Langlands.Endoscopy.Real.RealEllipticCommonFrame

/-! # Values of the related sum from special transporters and the splitting class -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal EllipticPlanes EllipticKilling EllipticSpin EllipticSplitting
open EllipticSum EllipticExpansion EllipticWhittakerSum
open EllipticTransport (Moves)
open EllipticCohomology (includeCircle)
open EllipticSliced (identity tuple connectedCharacter connectedCharacter_apply realSum relatedSum compare_sums)
open EllipticDiscriminant (Stable)
open EllipticPairing (Pairing Normalized)
open EllipticCompound (Dual Lifted compatible project)
open EllipticCross (blockFactor)

variable {m : ℕ} [NeZero m] {s t r : PairSigns m} {d : ℝˣ} {e : Chart d s}
  {E : ComplexChart e} {f : Chart d t} {F : ComplexChart f} {w : Fin m → ℕ}
  {R : ℂ} {D : Module.Dual ℂ (algebra m)} {g : Spin m} {q : cycles (diagram m)}
  {δ : full m d} {u : CompactElliptic m}

/-- A value obtained with some oriented target chart, normalized pairing and compatible
lifts of special transporters. The splitting character is evaluated on the source cycle. -/
def FactoredValue (E : ComplexChart e) (w : Fin m → ℕ) (q : cycles (diagram m))
    (η : H1 (diagram m) →* ℂˣ) (t : PairSigns m) (δ : full m d) (u : CompactElliptic m)
    (c' : Section r) (b : Half m → ℕ) (v : ℂ) : Prop :=
  ∃ (f : Chart d t) (F : ComplexChart f) (P : Pairing m)
    (j : Dual (identity m) ≃* (Lifted (identity m) →ₜ* ℂˣ))
    (z : SignedOrder m → EvenOrthogonal.special m (complexUnit d))
    (p : SignedOrder m → compatible (identity m)) (L : ∀ a, Stable (tuple u a)),
    F.Realizes δ u ∧ E.transition F ∈ EvenOrthogonal.special m (complexUnit d) ∧
    Normalized P ∧ (∀ x, j (project (identity m) x) = EllipticCompound.restrict (identity m) P x) ∧
    (∀ a, Moves E F (scaled fun i => (w i : ℝ)) a (z a).val) ∧
    (∀ a, E.Represents F (z a).val u (p a).val.1) ∧
    v = relatedSum c' (withSplitting η q fun a => EllipticCross.factor j (connectedCharacter r b) r b (p a) (L a)) b u

variable (h : CommonFrame R E w D g q) (ha : StrictAnti w) (hp : ∀ i, 0 < w i)
  (hδ : F.Realizes δ u) (hu : Function.Injective (eigenvalues (includeCircle m u)))
local notation "K" => scaled (fun i => (w i : ℝ))
local notation "B" => stableWeight w - torusRho m

include h ha hp hδ hu in
theorem CommonFrame.factored_eq (ht : E.transition F ∈ EvenOrthogonal.special m (complexUnit d))
    (η : H1 (diagram m) →* ℂˣ) (c' : Section r) {b : Half m → ℕ} (hb : b none = 0)
    {P : Pairing m} (hP : Normalized P)
    {j : Dual (identity m) ≃* (Lifted (identity m) →ₜ* ℂˣ)}
    (hj : ∀ x, j (project (identity m) x) = EllipticCompound.restrict (identity m) P x)
    (z : SignedOrder m → EvenOrthogonal.special m (complexUnit d)) (hz : ∀ a, Moves E F K a (z a).val)
    (p : SignedOrder m → compatible (identity m)) (hrep : ∀ a, E.Represents F (z a).val u (p a).val.1)
    (L : ∀ a, Stable (tuple u a)) :
    ∃ H : ∀ a, Preserves (p a).val.1, (∀ a, chamber (p a).val.1 (H a) ≠ 0) ∧
      relatedSum c' (withSplitting η q fun a => EllipticCross.factor j (connectedCharacter r b) r b (p a) (L a)) b u =
        weylSum P r b (fun a => (p a).val.1) H ∧
      weylSum P r b (fun a => (p a).val.1) H = relatedSum c' (blockFactor s t r u) b u := by
  have ha' : StrictAnti fun i => (w i : ℝ) := fun _ _ h => Nat.cast_lt.mpr (ha h)
  have hp' : ∀ i, 0 < (w i : ℝ) := fun i => Nat.cast_pos.mpr (hp i)
  obtain ⟨hK,hpos⟩ := scaled_order ha' hp'
  obtain ⟨c⟩ := exists_section realEllipticWeylSum t
  obtain ⟨n,x,hx⟩ := representatives F realEllipticWeyl hδ
  have hτ (a) : connectedCharacter r b (p a).val.2 =
      ellipticCharacter (b + EllipticCross.shift r) (a.pullCircle u) := by
    obtain ⟨p',⟨hr,he⟩,_⟩ := lift_exists E F realEllipticToral realEllipticWeyl hK hpos ht u a (z a) (hz a)
    have he' : p a = p' := first_injective (E.represents_unique F (hrep a) hr)
    rw [he',he]
    exact connectedCharacter_apply s t r b hb u a
  have hv := agreement E F expansionLemmas hP hj _ c c' b hb hK hpos ht hδ hu n x hx z hz p hrep hτ
  obtain ⟨H,_,hn,he,hf⟩ := with_factor h.1 η hv
  exact ⟨H,hn,hf.symm,he.symm.trans (compare_sums realEllipticWeylSum realEllipticConnected
    realEllipticCross c c' s b hb hu x (fun v => conjugate_coordinates F hδ (hx v).1 (hx v).2))⟩

include h ha hp hδ hu in
theorem CommonFrame.factoredValue_iff (η : H1 (diagram m) →* ℂˣ) (c' : Section r) (v : ℂ) :
    FactoredValue E w q η t δ u c' B v ↔ v = relatedSum c' (blockFactor s t r u) B u := by
  constructor
  · rintro ⟨_,_,_,_,z,p,L,hδ',ht,hP,hj,hz,hr,rfl⟩
    obtain ⟨_,_,he,hf⟩ := h.factored_eq ha hp hδ' hu ht η c' (b := B) rfl hP hj z hz p hr L
    exact he.trans hf
  · rintro rfl
    obtain ⟨f',F',hδ',ht,⟨c⟩,hh⟩ := h.2 t f F δ u hδ hu
    obtain ⟨P,j,_,_,hP,hj,_,⟨z,hz⟩,hz'⟩ := (hh r).2.2 c c'
    obtain ⟨p,⟨hr,_,L,_⟩,_⟩ := hz' z hz
    obtain ⟨_,_,he,hf⟩ := h.factored_eq ha hp hδ' hu ht η c' (b := B) rfl hP hj z hz p hr L
    exact ⟨f',F',P,j,z,p,L,hδ',ht,hP,hj,hz,hr,(he.trans hf).symm⟩

end Langlands.Endoscopy.Real.EllipticClifford
