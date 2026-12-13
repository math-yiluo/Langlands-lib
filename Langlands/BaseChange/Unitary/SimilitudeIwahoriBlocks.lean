import Langlands.BaseChange.Unitary.PrincipalSeriesInertStep
import Langlands.BaseChange.Unitary.SimilitudeIwahoriOrders

/-! # Blocks in the similitude Iwahori -/

noncomputable section

set_option autoImplicit false

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Shimura
open Langlands.GeneralLinear.BruhatNormalForm

namespace Langlands.GeneralLinear

variable {R : Type*} [CommRing R] {k : ℕ}

/-- The unitary subgroup for the antidiagonal form in a block of size `k`. -/
abbrev unitaryBlock (k : ℕ) (c : R ≃+* R) : Subgroup (GL (Fin k) R) :=
  (revTwist (n := k) c).toMonoidHom.eqLocus (MonoidHom.id _)

theorem mem_unitaryBlock (c : R ≃+* R) (A : GL (Fin k) R) :
    A ∈ unitaryBlock k c ↔ revTwist c A = A := Iff.rfl

end Langlands.GeneralLinear

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

theorem revTwist_toPi_fixed {g : C.G} (hg : C.twistPi (C.toPi g) = C.toPi g)
    (w : C.unitary.FixedIndex) :
    revTwist (C.unitary.fixedConj w w.property) (C.toPi g w) = C.toPi g w := by
  apply Units.ext
  ext i j
  rw [revTwist_entry]
  exact (C.toPi_entry_of_twistPi_fixed hg w i j).symm

theorem twistPi_toPi_of_mem_oppositeRadical {g : C.G} (hg : g ∈ C.oppositeRadical) :
    C.twistPi (C.toPi g) = C.toPi g := by
  have hg' := (C.mem_oppositeRadical_iff g).mp hg
  let s : ∀ w, GeneralLinear n (C.unitary.B w) :=
    MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := C.unitary.R) (C.multiplier g)⁻¹)
  have hs : C.twistPi (C.toPi g) = s * C.toPi g := C.twistPi_toPi g
  have hs1 : s = 1 := by
    have he : s = C.twistPi (C.toPi g) * (C.toPi g)⁻¹ := by rw [hs, mul_inv_cancel_right]
    have hl : s ∈ piLower n C.unitary.B := by
      rw [he]
      exact mul_mem (C.twistPi_mem_piLower hg') (inv_mem hg')
    funext w
    have hdiag := (mem_lowerUnipotent_iff _ _ _).mp ((Subgroup.mem_pi _).mp hl w trivial) |>.2
    apply Units.ext
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Pi.one_apply, Units.val_one, Matrix.one_apply_eq]
      exact hdiag i
    · rw [Pi.one_apply, Units.val_one, Matrix.one_apply_ne hij]
      change C.scalarMatrix ((↑(C.multiplier g)⁻¹ : S)) w i j = 0
      rw [C.scalarMatrix_apply, ite_eq_right hij]
  rw [hs, hs1, one_mul]

section Embedding

variable [LinearOrder C.unitary.W] {k : ℕ}
  (w : C.unitary.FixedIndex) (ι : Fin k ↪ Fin n)
  (hrev : ∀ i, ι i.rev = (ι i).rev)

/-- A unitary block on reversal-stable coordinates in a fixed coefficient factor. -/
def fixedBlockEmbedding : unitaryBlock k (C.unitary.fixedConj w w.property) →* C.G :=
  C.unitaryInclusion.comp (MonoidHom.codRestrict
    (MulEquiv.piUnits.symm.toMonoidHom.comp ((C.unitary.fixedPi w).comp
      ((blockEmbed ι).comp (unitaryBlock k _).subtype)))
    C.unitary.G fun A => C.unitary.fixedPi_mem_G w
      ((C.fixedTwist_apply w _).trans
        ((revTwist_blockEmbed _ hrev _).trans
          (congrArg (blockEmbed ι)
            (show revTwist _ (A : GL (Fin k) (C.unitary.B w)) = A from A.property)))))

theorem toPi_fixedBlockEmbedding (A : unitaryBlock k (C.unitary.fixedConj w w.property))
    (v : C.unitary.W) :
    C.toPi (C.fixedBlockEmbedding w ι hrev A) v =
      C.unitary.fixedPi w (blockEmbed ι (A : GL (Fin k) (C.unitary.B w))) v := by
  rw [fixedBlockEmbedding, MonoidHom.comp_apply, toPi_unitaryInclusion]
  simp [UnramifiedUnitaryDatum.matrixComponent]

theorem toPi_fixedBlockEmbedding_self (A : unitaryBlock k (C.unitary.fixedConj w w.property)) :
    C.toPi (C.fixedBlockEmbedding w ι hrev A) w =
      blockEmbed ι (A : GL (Fin k) (C.unitary.B w)) := by
  rw [toPi_fixedBlockEmbedding]
  simp [UnramifiedUnitaryDatum.fixedPi]

theorem toPi_fixedBlockEmbedding_of_ne (A : unitaryBlock k (C.unitary.fixedConj w w.property))
    {v : C.unitary.W} (hv : v ≠ w) :
    C.toPi (C.fixedBlockEmbedding w ι hrev A) v = 1 := by
  rw [toPi_fixedBlockEmbedding]
  simp [UnramifiedUnitaryDatum.fixedPi, Pi.mulSingle_eq_of_ne hv]

theorem twistPi_toPi_fixedBlockEmbedding (A : unitaryBlock k (C.unitary.fixedConj w w.property)) :
    C.twistPi (C.toPi (C.fixedBlockEmbedding w ι hrev A)) =
      C.toPi (C.fixedBlockEmbedding w ι hrev A) :=
  C.twistPi_toPi_of_multiplier_eq_one (C.multiplier_unitaryInclusion _)

end Embedding

/-- Strict lower bounds in the conjugate factor follow from the strict lower
bounds in the inverse and the valuation-preserving coefficient map. -/
theorem toPi_bar_strict_lower {g : C.G} (hfix : C.twistPi (C.toPi g) = C.toPi g)
    {w : C.unitary.W} (hint : C.toPi g w ∈ integralMatrices (C.unitary.B w) n)
    (hstrict : ∀ i j, j < i → valuation (C.unitary.B w) ((C.toPi g w).val i j) < 1)
    (i j : Fin n) (hji : j < i) :
    valuation (C.unitary.B (C.unitary.bar w)) ((C.toPi g (C.unitary.bar w)).val i j) < 1 := by
  have hinv : ∀ i j, j < i → valuation (C.unitary.B w) (((C.toPi g w)⁻¹).val i j) < 1 := by
    obtain ⟨h₁, h₂⟩ := (mem_integralMatrices_iff _).mp hint
    exact C.lowerIwahori_inv (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) h₁ h₂ hstrict
  have hbar : ∀ i j, j < i →
      valuation (C.unitary.B (C.unitary.bar (C.unitary.bar w)))
        (((C.toPi g (C.unitary.bar (C.unitary.bar w)))⁻¹).val i j) < 1 := by
    rw [C.unitary.bar_involutive]
    exact hinv
  rw [C.toPi_entry_of_twistPi hfix]
  exact (LocalField.valuation_lt_one_map_iff (C.unitary.c (C.unitary.bar w))
    (C.unitary.continuous_c _) (C.unitary.continuous_c_symm _) _).mpr
      (hbar _ _ (Fin.rev_lt_rev.mpr hji))

theorem mem_iwahori_of_components [IsTopologicalRing S] [T2Space S] [NeZero n]
    {g : C.G} (hfix : C.twistPi (C.toPi g) = C.toPi g)
    {w : C.unitary.W} (hint : C.toPi g w ∈ integralMatrices (C.unitary.B w) n)
    (hstrict : ∀ i j, j < i → valuation (C.unitary.B w) ((C.toPi g w).val i j) < 1)
    (hother : ∀ v, v ≠ w → v ≠ C.unitary.bar w →
      C.toPi g v ∈ integralMatrices (C.unitary.B v) n ∧
      ∀ i j, j < i → valuation (C.unitary.B v) ((C.toPi g v).val i j) < 1) :
    g ∈ C.iwahori := by
  apply (C.mem_iwahori_iff_components g).mpr
  intro v
  by_cases hv : v = w
  · subst v
    exact ⟨hint, hstrict⟩
  by_cases hv' : v = C.unitary.bar w
  · subst v
    exact ⟨C.toPi_bar_mem_integralMatrices hfix hint, C.toPi_bar_strict_lower hfix hint hstrict⟩
  exact hother v hv hv'

theorem mem_iwahori_of_component [IsTopologicalRing S] [T2Space S] [NeZero n]
    {g : C.G} (hfix : C.twistPi (C.toPi g) = C.toPi g)
    {w : C.unitary.W} (hint : C.toPi g w ∈ integralMatrices (C.unitary.B w) n)
    (hstrict : ∀ i j, j < i → valuation (C.unitary.B w) ((C.toPi g w).val i j) < 1)
    (hother : ∀ v, v ≠ w → v ≠ C.unitary.bar w → C.toPi g v = 1) :
    g ∈ C.iwahori := by
  refine C.mem_iwahori_of_components hfix hint hstrict fun v hv hv' => ?_
  rw [hother v hv hv']
  refine ⟨one_mem _, fun i j hji => ?_⟩
  rw [Units.val_one, Matrix.one_apply_ne hji.ne', map_zero]
  exact zero_lt_one

theorem blockEmbed_strict_lower {k : ℕ} {ι : Fin k ↪ Fin n} (hι : StrictMono ι)
    {w : C.unitary.W} {A : GL (Fin k) (C.unitary.B w)}
    (hA : ∀ i j, j < i → valuation (C.unitary.B w) (A.val i j) < 1)
    (i j : Fin n) (hji : j < i) :
    valuation (C.unitary.B w) ((blockEmbed ι A).val i j) < 1 := by
  by_cases hi : i ∈ Set.range ι
  · by_cases hj : j ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [blockEmbed_apply_range]
      exact hA _ _ ((hι.lt_iff_lt).mp hji)
    · rw [blockEmbed_apply_right _ _ _ hj, Matrix.one_apply_ne hji.ne', map_zero]
      exact zero_lt_one
  · rw [blockEmbed_apply_left _ _ hi, Matrix.one_apply_ne hji.ne', map_zero]
    exact zero_lt_one

theorem mem_iwahori_of_block [IsTopologicalRing S] [T2Space S] [NeZero n] {k : ℕ}
    {ι : Fin k ↪ Fin n} (hι : StrictMono ι) {g : C.G}
    (hfix : C.twistPi (C.toPi g) = C.toPi g)
    {w : C.unitary.W} {A : GL (Fin k) (C.unitary.B w)}
    (hself : C.toPi g w = blockEmbed ι A)
    (hother : ∀ v, v ≠ w → v ≠ C.unitary.bar w → C.toPi g v = 1)
    (hint : A ∈ integralMatrices (C.unitary.B w) k)
    (hstrict : ∀ i j, j < i → valuation (C.unitary.B w) (A.val i j) < 1) :
    g ∈ C.iwahori := by
  obtain ⟨hval, hinv⟩ := (mem_integralMatrices_iff _).mp hint
  exact C.mem_iwahori_of_component hfix (hself ▸ blockEmbed_mem_integralMatrices ι hval hinv)
    (hself ▸ C.blockEmbed_strict_lower hι hstrict) hother

/-- A multiplier-one block embedding whose components are trivial off one factor orbit. -/
structure IwahoriBlockEmbedding (w : C.unitary.W) {k : ℕ} (ι : Fin k ↪ Fin n)
    (D : Subgroup (GL (Fin k) (C.unitary.B w))) where
  hom : D →* C.G
  selected : ∀ A : D, C.toPi (hom A) w = blockEmbed ι A.val
  offOrbit : ∀ (A : D) (v : C.unitary.W), v ≠ w → v ≠ C.unitary.bar w →
    C.toPi (hom A) v = 1
  twistFixed : ∀ A : D, C.twistPi (C.toPi (hom A)) = C.toPi (hom A)

namespace IwahoriBlockEmbedding

variable {C} {k : ℕ} {w : C.unitary.W} {ι : Fin k ↪ Fin n}
  {D : Subgroup (GL (Fin k) (C.unitary.B w))} (E : C.IwahoriBlockEmbedding w ι D)

theorem eq_of_selected [IsTopologicalRing S] [T2Space S] [NeZero n] {A : D} {g : C.G}
    (hg : C.twistPi (C.toPi g) = C.toPi g)
    (hoff : ∀ v, v ≠ w → v ≠ C.unitary.bar w → C.toPi g v = 1)
    (hself : C.toPi g w = blockEmbed ι A.val) : E.hom A = g := by
  have h := (E.selected A).trans hself.symm
  apply C.toPi_injective
  funext v
  by_cases hv : v = w
  · subst v
    exact h
  by_cases hv' : v = C.unitary.bar w
  · rw [hv']
    exact C.toPi_bar_eq_of_eq (E.twistFixed A) hg h
  rw [E.offOrbit A v hv hv', hoff v hv hv']

theorem mem_iwahori [IsTopologicalRing S] [T2Space S] [NeZero n]
    (hι : StrictMono ι) (A : D) (hint : A.val ∈ integralMatrices (C.unitary.B w) k)
    (hstrict : ∀ i j, j < i → valuation (C.unitary.B w) (A.val.val i j) < 1) :
    E.hom A ∈ C.iwahori :=
  C.mem_iwahori_of_block hι (E.twistFixed A) (E.selected A) (E.offOrbit A) hint hstrict

/-- Monomial conjugation of an orbit-supported block can be checked on the
selected component and on its nonzero off-diagonal entries. -/
theorem monomial_conj_mem_iwahori [IsTopologicalRing S] [T2Space S] [NeZero n]
    (π : Sˣ) (hπ : ∀ v, (C.unitary.localData v).discreteValuation (C.scalar (π : S) v) =
      WithZero.exp (-1 : ℤ)) {a : C.G} {p : C.unitary.W → Equiv.Perm (Fin n)}
    {e : C.unitary.W → Fin n → ℤ} (hp : C.IsMirrorFamily p) (he : C.IsMirrorExponent e)
    (ha : C.toPi a = C.monomialPi π p e) (A : D) (hA : E.hom A ∈ C.iwahori)
    (h : ∀ i j, i ≠ j → (blockEmbed ι A.val).val i j ≠ 0 →
      (C.unitary.localData w).discreteValuation ((blockEmbed ι A.val).val i j) ≤
        WithZero.exp (-C.monomialOrder p e w i j)) :
    a * E.hom A * a⁻¹ ∈ C.iwahori := by
  have hw := (C.monomial_conj_component_iff π hπ ha hA w).mpr (by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa [monomialOrder, iwahoriOrder] using
        (C.mem_iwahori_iff_bounds (E.hom A)).mp hA |>.1 w i i
    · rw [E.selected]
      by_cases hz : (blockEmbed ι A.val).val i j = 0
      · simp [hz]
      exact h i j hij hz)
  have haf : C.twistPi (C.toPi a) = C.toPi a := by
    rw [ha]
    exact C.twistPi_monomialPi π hp he
  refine C.mem_iwahori_of_component ?_ hw.1 hw.2 ?_
  · simp only [map_mul, map_inv, haf, E.twistFixed]
  · intro v hv hv'
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, E.offOrbit A v hv hv',
      mul_one, mul_inv_cancel]

end IwahoriBlockEmbedding

section BlockEmbeddings

variable [LinearOrder C.unitary.W] {k : ℕ} (ι : Fin k ↪ Fin n)

/-- The block embedding in a paired coefficient factor. -/
def pairedIwahoriBlock (w : C.unitary.PairedIndex)
    (D : Subgroup (GL (Fin k) (C.unitary.B w))) : C.IwahoriBlockEmbedding w ι D where
  hom := (C.pairedElement w).comp ((blockEmbed ι).comp D.subtype)
  selected A := C.toPi_pairedElement_self w (blockEmbed ι A.val)
  offOrbit A _ hv hv' := C.toPi_pairedElement_of_ne w (blockEmbed ι A.val) hv hv'
  twistFixed A := C.twistPi_toPi_pairedElement w (blockEmbed ι A.val)

/-- The block embedding on reversal-stable coordinates in a fixed coefficient factor. -/
def fixedIwahoriBlock (w : C.unitary.FixedIndex) (hrev : ∀ i, ι i.rev = (ι i).rev) :
    C.IwahoriBlockEmbedding w ι (unitaryBlock k (C.unitary.fixedConj w w.property)) where
  hom := C.fixedBlockEmbedding w ι hrev
  selected := C.toPi_fixedBlockEmbedding_self w ι hrev
  offOrbit A _ hv _ := C.toPi_fixedBlockEmbedding_of_ne w ι hrev A hv
  twistFixed := C.twistPi_toPi_fixedBlockEmbedding w ι hrev

end BlockEmbeddings

end Langlands.BaseChange.Unitary.SimilitudeModel
