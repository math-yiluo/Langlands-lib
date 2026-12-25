import Langlands.Stabilization.Global.HeckeBlocks

/-! # Assembly of the standard labels of proper factors: proof

`heckeBlocks` proves `HeckeBlocksStatement`. For an ambient parameter, the
field `shifts` identifies the radius of its shifted coordinates with its label
`t`, and the field `satake` gives its polynomials on the standard summands.
Separation of Frobenius classes at almost every place then identifies the
finite label. The coordinates and polynomials of a block sum are additive, so
the product and Levi patterns are the coordinates and polynomials of the
parameters `s + r` and `s + dual A s + r`.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.ArchimedeanGL
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.NormOneLeviInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe u
variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}

namespace HeckeParameter

/-- The half-sum shift is real, so it does not change imaginary parts. -/
private theorem im_shifted {n : ℕ} (w : Fin n → ℂ) (i : Fin n) :
    (LinearParameters.shifted w i).im = (w i).im := by
  simp [LinearParameters.shifted]

/-- The same for the shift written in `imaginaryInfinitesimalNorm`. -/
private theorem im_weight_shift {n : ℕ} (w : Fin n → ℂ) (i : Fin n) :
    (w i + ((((n : ℝ) - 1) / 2 - (i.val : ℝ)) : ℂ)).im = (w i).im := by
  simp

variable (P : HeckeParameter Z K A N)

/-- The radius of the coordinates of an ambient parameter is its label `t`. -/
private theorem radius_arch (ψ : LinearParameters A N) :
    radius K N (P.arch ψ.val.val) = P.t ψ := by
  have h : P.arch ψ.val.val =
      fun j => Finset.univ.val.map (LinearParameters.shifted (P.weight ψ j)) :=
    funext fun j => (P.shifts ψ j).symm
  rw [h]
  unfold radius t imaginaryInfinitesimalNorm
  simp only [Multiset.map_map, Function.comp_def, Finset.sum_map_val, im_shifted,
    im_weight_shift]

/-- The block polynomial of an ambient parameter is the polynomial of `satake`. -/
private theorem poly_eq (ψ : LinearParameters A N) (w : FinitePlace K) :
    P.poly ψ.val.val w =
      LinearParameters.polynomial (P.finite w) (Ideal.absNorm w.asIdeal) ψ := rfl

/-- The local comparison at `(t, c)` for the coordinates and polynomials of an
ambient parameter holds exactly when its two labels are `t` and `c`. -/
private theorem reads_iff (hP : P.Separates) (t : ℝ) (c : Z.U.CA Z.D)
    (ψ : LinearParameters A N) :
    P.Reads t c (P.arch ψ.val.val) (P.poly ψ.val.val) ↔ P.t ψ = t ∧ P.c ψ = c := by
  rw [Reads, radius_arch]
  constructor
  · rintro ⟨ht, S, b, hb, hS⟩
    refine ⟨ht, ?_⟩
    rw [← hb]
    apply Subtype.ext
    change (P.family ψ).val.toClass = b.val.toClass
    apply Quotient.sound
    change ∀ᶠ v in cofinite, ∀ hx : v ∉ P.bad ψ, ∀ hy : v ∉ S,
      (P.family ψ).val.value v hx = b.val.value v hy
    filter_upwards [hP, hS] with v hsep hread hx hy
    have hv : v ∉ Z.U.bad := fun h => hy (b.val.good h)
    have key := hsep hv (Quotient.out ((P.family ψ).val.value v hx))
      (Quotient.out (b.val.value v hy)) (fun w => by
        have h1 := P.satake ψ v hx w _ (Quotient.out_eq ((P.family ψ).val.value v hx))
        have h2 := hread hy w _ (Quotient.out_eq (b.val.value v hy))
        rw [poly_eq] at h2
        exact h1.trans h2.symm)
    rwa [Quotient.out_eq, Quotient.out_eq] at key
  · rintro ⟨ht, hc⟩
    exact ⟨ht, P.bad ψ, P.family ψ, hc, Eventually.of_forall fun v hv w x hx =>
      P.satake ψ v hv w x hx⟩

/-- The coordinates of a sum of blocks are the union of the coordinates. -/
private theorem arch_add (s r : FormalSum A.Class) (j : EmbeddingIndex K) :
    P.arch (s + r) j = P.arch s j + P.arch r j :=
  Multiset.add_bind _ _ _

/-- The polynomial of a sum of blocks is the product of the polynomials. -/
private theorem poly_add (s r : FormalSum A.Class) (w : FinitePlace K) :
    P.poly (s + r) w = P.poly s w * P.poly r w := by
  simp only [poly, Multiset.map_add, Multiset.prod_add]

end HeckeParameter

private theorem degree_add (s r : FormalSum A.Class) : degree (s + r) = degree s + degree r := by
  simp only [degree, Multiset.map_add, Multiset.sum_add]

private theorem degree_dual (s : FormalSum A.Class) : degree (dual A s) = degree s := by
  simp only [degree, dual, Multiset.map_map]
  rfl

private theorem dual_add (s r : FormalSum A.Class) : dual A (s + r) = dual A s + dual A r :=
  Multiset.map_add _ _ _

private theorem dualBlock_dualBlock (b : Block A.Class) : dualBlock A (dualBlock A b) = b := by
  obtain ⟨m, l, n⟩ := b
  change (⟨m, A.dual m (A.dual m l), n⟩ : Block A.Class) = ⟨m, l, n⟩
  rw [A.involutive m l]

private theorem dual_dual (s : FormalSum A.Class) : dual A (dual A s) = s := by
  rw [dual, dual, Multiset.map_map]
  exact (Multiset.map_congr rfl fun b _ => dualBlock_dualBlock b).trans (Multiset.map_id s)

/-- Assembly and strict descent for the proper product and proper Levi terms
in the preliminary comparison. -/
theorem heckeBlocks : HeckeBlocksStatement.{u} := by
  intro F _ _ K _ _ _ A N Z P hP t c
  have h1 : ∀ ψ : LinearParameters A N,
      P.Reads t c (P.arch ψ.val.val) (P.poly ψ.val.val) ↔ P.t ψ = t ∧ P.c ψ = c :=
    fun ψ => P.reads_iff hP t c ψ
  have h2 : ∀ s r, P.ProductBlocks t c s r → degree s < N ∧ degree r < N ∧
      ∃ ψ : LinearParameters A N, ψ.val.val = s + r ∧ P.t ψ = t ∧ P.c ψ = c := by
    rintro s r ⟨hs, hr, hd, hsd, hrd, hreads⟩
    have hsd' : dual A s = s := hsd
    have hrd' : dual A r = r := hrd
    refine ⟨by omega, by omega, ⟨⟨s + r, by rw [degree_add]; exact hd⟩, ?_⟩, rfl, ?_⟩
    · change dual A (s + r) = s + r
      rw [dual_add, hsd', hrd']
    · apply (h1 _).mp
      change P.Reads t c (P.arch (s + r)) (P.poly (s + r))
      have ha : P.arch (s + r) = fun j => P.arch s j + P.arch r j :=
        funext (P.arch_add s r)
      have hp : P.poly (s + r) = fun w => P.poly s w * P.poly r w :=
        funext (P.poly_add s r)
      rw [ha, hp]
      exact hreads
  have h3 : ∀ s r, P.LeviBlocks t c s r → degree s < N ∧ degree r < N ∧
      ∃ ψ : LinearParameters A N, ψ.val.val = s + dual A s + r ∧ P.t ψ = t ∧ P.c ψ = c := by
    rintro s r ⟨hs, hd, hrd, hreads⟩
    have hrd' : dual A r = r := hrd
    refine ⟨by omega, by omega,
      ⟨⟨s + dual A s + r, by rw [degree_add, degree_add, degree_dual]; omega⟩, ?_⟩, rfl, ?_⟩
    · change dual A (s + dual A s + r) = s + dual A s + r
      rw [dual_add, dual_add, dual_dual, hrd', add_comm (dual A s) s]
    · apply (h1 _).mp
      change P.Reads t c (P.arch (s + dual A s + r)) (P.poly (s + dual A s + r))
      have ha : P.arch (s + dual A s + r) =
          fun j => P.arch s j + P.arch (dual A s) j + P.arch r j :=
        funext fun j => by rw [P.arch_add, P.arch_add]
      have hp : P.poly (s + dual A s + r) =
          fun w => P.poly s w * P.poly (dual A s) w * P.poly r w :=
        funext fun w => by rw [P.poly_add, P.poly_add]
      rw [ha, hp]
      exact hreads
  refine ⟨h1, h2, h3, fun hno s r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨-, -, ψ, -, ht, hc⟩ := h2 s r h
    exact hno ⟨ψ, ht, hc⟩
  · obtain ⟨-, -, ψ, -, ht, hc⟩ := h3 s r h
    exact hno ⟨ψ, ht, hc⟩

end Langlands.Stabilization.Global
