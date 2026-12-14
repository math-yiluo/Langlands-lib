import Langlands.BaseChange.WeylTorusConjugatorHeight
import Langlands.Representation.Jacquet.SlopeDiscriminant

/-! # Weyl factors for separated groups of roots -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear.Iwasawa JacquetLanglands _root_.Polynomial

variable {F E : Type*} [Field F] [Field E] {r : ℕ}

/-- The diagonal entries simultaneously enumerate the roots and compute the Weyl factor. -/
theorem weyl_root_enumeration (φ : F →+* E) (g : GeneralLinear r F)
    (hr : IsRegularSemisimple g) (hs : (g.val.charpoly.map φ).Splits) :
    ∃ a : Fin r → Eˣ, Function.Injective a ∧
      (∀ x : Eˣ, (g.val.charpoly.map φ).IsRoot (x : E) ↔ ∃ j, a j = x) ∧
      φ (weylDiscriminant g) = ∏ p ∈ (Finset.univ : Finset (Fin r)).offDiag,
        (1 - (a p.1 : E) / a p.2) := by
  classical
  let A := Matrix.GeneralLinearGroup.map φ g
  have hA : A.val.charpoly = g.val.charpoly.map φ := Matrix.charpoly_map _ _
  have hsep : A.val.charpoly.Separable := hA.symm ▸ hr.map
  obtain ⟨q, d, hd, hq⟩ := WeylTorus.exists_mul_eq_diagonal_mul _ hsep (hA.symm ▸ hs)
  have hD : (q * A * q⁻¹).val = Matrix.diagonal d := by
    rw [Units.val_mul, Units.val_mul, hq, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨b, hb⟩ := Matrix.isUnit_diagonal.mp (hD ▸ (q * A * q⁻¹).isUnit)
  let a (j : Fin r) := Units.map (Pi.evalMonoidHom (fun _ : Fin r => E) j) b
  have ha (j) : (a j : E) = d j := congrFun hb j
  refine ⟨a, fun i j he => hd (by rw [← ha i, ← ha j, he]), ?_, ?_⟩
  · intro x
    have he : (q * A * q⁻¹).val.charpoly = A.val.charpoly := by
      rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    rw [← hA, ← he, hD, Matrix.charpoly_diagonal, isRoot_prod]
    simp only [Finset.mem_univ, true_and, IsRoot, eval_sub, eval_X, eval_C, sub_eq_zero,
      Units.ext_iff, ha, eq_comm]
  · refine map_weylDiscriminant_eq_prod_of_conj φ g q⁻¹ a (Units.ext ?_)
    rw [inv_inv, show Matrix.GeneralLinearGroup.map φ g = A from rfl, hD, diagonalUnits_val]
    exact congrArg Matrix.diagonal (funext ha).symm

private theorem offDiag_sigma {ι : Type*} [Fintype ι] {d : ι → ℕ} {R : Type*} [CommMonoid R]
    (e : (Σ i, Fin (d i)) ≃ Fin r) (f : Fin r × Fin r → R)
    (h : ∀ i j, i ≠ j → ∀ a b, f (e ⟨i, a⟩, e ⟨j, b⟩) = 1) :
    ∏ p ∈ (Finset.univ : Finset (Fin r)).offDiag, f p =
      ∏ i, ∏ p ∈ (Finset.univ : Finset (Fin (d i))).offDiag, f (e ⟨i, p.1⟩, e ⟨i, p.2⟩) := by
  classical
  rw [Jacquet.prod_offDiag_eq_prod_prod, ← e.prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Jacquet.prod_offDiag_eq_prod_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← e.prod_comp, Fintype.prod_sigma, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    exact Finset.prod_eq_one fun b _ => by simp [h i j hji.symm]
  · simp

/-- A partition of the roots after scalar extension, with trivial absolute values
for the cross terms, gives a product formula for the absolute Weyl discriminant. -/
def SeparatedWeylProduct (F E : Type*) [Field F] [Field E] (φ : F →+* E)
    (v : AbsoluteValue E ℝ) (r : ℕ) : Prop :=
  ∀ (g : GeneralLinear r F), IsRegularSemisimple g → (g.val.charpoly.map φ).Splits →
  ∀ (ι : Type*) [Fintype ι] (L : ι → Type*) [∀ i, Field (L i)]
    (ψ : ∀ i, L i →+* E) (d : ι → ℕ) (B : ∀ i, GeneralLinear (d i) (L i)),
    (∑ i, d i) = r →
    (∀ i, (B i).val.charpoly.map (ψ i) ∣ g.val.charpoly.map φ) →
    (∀ i j, i ≠ j → ∀ x y : Eˣ, ((B i).val.charpoly.map (ψ i)).IsRoot (x : E) →
      ((B j).val.charpoly.map (ψ j)).IsRoot (y : E) → v (1 - (x : E) / y) = 1) →
    v (φ (weylDiscriminant g)) = ∏ i, v (ψ i (weylDiscriminant (B i)))

set_option maxHeartbeats 600000 in
theorem separatedWeylProduct (φ : F →+* E) (v : AbsoluteValue E ℝ) :
    SeparatedWeylProduct F E φ v r := by
  classical
  intro g hg hs ι _ L _ ψ d B hcard hdvd hsep
  obtain ⟨a, _, ha, hD⟩ := weyl_root_enumeration φ g hg hs
  have hr (i : ι) : IsRegularSemisimple (B i) := by
    change (B i).val.charpoly.Separable
    rw [← separable_map (f := ψ i)]
    exact Separable.of_dvd hg.map (hdvd i)
  have h0 := (g.val.charpoly_monic.map φ).ne_zero
  choose b hb hb' hD' using fun i => weyl_root_enumeration (ψ i) (B i) (hr i)
    (hs.of_dvd h0 (hdvd i))
  have hroot (i) (k) := (hb' i (b i k)).mpr ⟨k, rfl⟩
  choose t ht using fun i k => (ha _).mp ((hroot i k).dvd (hdvd i))
  let T (p : Σ i, Fin (d i)) := t p.1 p.2
  have hc : Fintype.card (Σ i, Fin (d i)) = Fintype.card (Fin r) := by
    simp [Fintype.card_sigma, hcard]
  have hi : Function.Injective T := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    have he : b i k = b j l := (ht i k).symm.trans ((congrArg a h).trans (ht j l))
    by_cases hij : i = j
    · subst j; rw [hb i he]
    · have h1 := hsep i j hij _ _ (hroot i k) (hroot j l)
      rw [he, div_self (b j l).ne_zero, sub_self, map_zero] at h1
      exact (zero_ne_one h1).elim
  let e := Equiv.ofBijective T ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, hc⟩)
  have he (i k) : a (e ⟨i, k⟩) = b i k := ht i k
  rw [hD, map_prod, offDiag_sigma e]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [hD', map_prod]
    simp only [he]
  · intro i j hij k l
    rw [he, he]
    exact hsep i j hij _ _ (hroot i k) (hroot j l)

end Langlands.BaseChange
