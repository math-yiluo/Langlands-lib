import Langlands.Endoscopy.CoTempered.Initial.StandardShape
import Langlands.Endoscopy.CoTempered.DiagramGamma

noncomputable section
namespace Langlands.Endoscopy.CoTempered.InitialOrdinary
open Parameter Parameter.LocalKind StandardParameter Matrix MainDiagram
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u w

private theorem reverseMatrix (a b c d : ℂ) :
    ∃ x y z : ℂ, -x*x - y*z = 1 ∧ (a-d)*x + c*y + b*z = 0 := by
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · exact ⟨0,1,-1,by norm_num, by simp [hc,hb]⟩
    exact ⟨Complex.I,0,-((a-d)*Complex.I)/b,by simp [Complex.I_mul_I],by field_simp; ring⟩
  exact ⟨Complex.I,-((a-d)*Complex.I)/c,0,by simp [Complex.I_mul_I],by field_simp; ring⟩

private theorem slReverse (d : SL₂) : ∃ x : SL₂, x * d = d⁻¹ * x := by
  obtain ⟨x,y,z,h,k⟩ := reverseMatrix (d.val 0 0) (d.val 0 1) (d.val 1 0) (d.val 1 1)
  refine ⟨⟨!![x,y;z,-x], by rw [det_fin_two_of]; linear_combination h⟩, ?_⟩
  apply Subtype.ext
  change !![x,y;z,-x] * d.val = adjugate d.val * !![x,y;z,-x]
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination k

private theorem arthurInv (d : SL₂) (n : ℕ+) :
    trace (GlobalGL.arthurHom n d⁻¹).val = trace (GlobalGL.arthurHom n d).val := by
  obtain ⟨x,h⟩ := slReverse d
  rw [eq_mul_inv_iff_mul_eq.mpr h.symm, map_mul,map_mul,map_inv]
  exact trace_units_conj _ _

variable {W : Type w} {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {m : W → ℕ} {N : ℕ} (c : Option (QuadraticWeilLift F E))

private theorem reflectedCharacter (φ : LRep nonarchimedean (weilSubgroup F E) N)
    (t : weilSubgroup F E × SL₂) : character (reflect c φ) t =
      character φ (((weilAction c).c t.1)⁻¹,t.2⁻¹) := by
  cases c with
  | none =>
    change trace ((φ.val t)⁻¹).val.transpose = trace (φ.val t⁻¹).val
    rw [trace_transpose,map_inv]
  | some s =>
    change trace ((φ.val (s.action t.1,t.2))⁻¹).val.transpose =
      trace (φ.val ((s.action t.1,t.2)⁻¹)).val
    rw [trace_transpose,map_inv]

private theorem halfInv (w : weilSubgroup F E) (k : ℤ) :
    ((artinNorm F E).half (((weilAction c).c w)⁻¹) : ℂ) ^ k =
      ((artinNorm F E).half w : ℂ) ^ (-k) := by
  have hc : (artinNorm F E).halfCharacter ((weilAction c).c w) =
      (artinNorm F E).halfCharacter w := by
    cases c with
    | none => rfl
    | some s => exact s.halfCharacter_action w
  change (((artinNorm F E).halfCharacter (((weilAction c).c w)⁻¹)) : ℂ) ^ k =
    (((artinNorm F E).halfCharacter w) : ℂ) ^ (-k)
  rw [map_inv,hc,Units.val_inv_eq_inv_val,_root_.inv_zpow,_root_.zpow_neg]

private theorem selfDualTrace {G : Type u} [Group G] (D : ConjugationData G)
    (A : G →* ComplexGL N) (hd : IsConjugateSelfDual D A) (w : G) :
    trace (A ((D.c w)⁻¹)).val = trace (A w).val := by
  obtain ⟨g,hg⟩ := hd
  rw [← trace_units_conj g (A w).val, hg, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
    trace_transpose, map_inv]

variable (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))

theorem reflectedTerm (φ : LRep nonarchimedean (weilSubgroup F E) N)
    (z : W × ℤ × ℕ)
    (hφ : ∀ t, character φ t = term ρ z t)
    (hd : ∀ w, trace ((ρ z.1).val (((weilAction c).c w)⁻¹,1)).val =
      trace ((ρ z.1).val (w,1)).val) (t : weilSubgroup F E × SL₂) :
    character (reflect c φ) t = term ρ (z.1,-z.2.1,z.2.2) t := by
  rw [reflectedCharacter,hφ]
  simp only [term,hd,halfInv,arthurInv]

theorem blockDual {n : ℕ} (A : LRep nonarchimedean (weilSubgroup F E) n)
    (hA : ∀ d : SL₂, A.val (1,d) = 1)
    (hd : IsConjugateSelfDual (weilAction c) (wdWeil (artinNorm F E) A)) (w : weilSubgroup F E) :
    trace (A.val (((weilAction c).c w)⁻¹,1)).val = trace (A.val (w,1)).val := by
  have he : ∀ v, wdWeil (artinNorm F E) A v = A.val (v,1) := by
    intro v
    change A.val (v,(artinNorm F E).diagonal v) = _
    rw [show (v,(artinNorm F E).diagonal v) = (v,1) * (1,(artinNorm F E).diagonal v) by simp,
      map_mul,hA,mul_one]
  rw [← he,← he]
  exact selfDualTrace _ _ hd w

end Langlands.Endoscopy.CoTempered.InitialOrdinary
