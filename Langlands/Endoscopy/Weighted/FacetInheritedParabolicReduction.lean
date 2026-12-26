import Langlands.Endoscopy.Weighted.FacetInheritedParabolic
import Langlands.Endoscopy.Weighted.FacetMovedIntegral
import Langlands.Endoscopy.Weighted.FacetFaceRadical
import Langlands.Endoscopy.Weighted.FacetLeviSlice
import Langlands.Endoscopy.Weighted.FacetHeightLaw
import Langlands.Endoscopy.Weighted.FacetInheritedTop
import Langlands.Endoscopy.Weighted.FacetFaceAverageProof
import Langlands.Endoscopy.Weighted.FacetRadicalIntegralProof
import Langlands.Endoscopy.Weighted.FacetLeviParabolicsProof
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetSubsystemLatticeProof

/-! # Waldspurger C, Lemma 5.4, from the descent of §5.3

For a parabolic whose Levi is a proper face, the moved integral is a face
average (`RadicalMeasure.integral_eq_slice`), and the descent of §5.3
(`FaceAverageStatement`) expands it. Its top term is one more correction.
For a parabolic whose Levi has all the roots, the formula is
`FullParabolicStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

/-- Waldspurger C, Lemma 5.4, when the parabolic is the whole group: its Levi
has all the roots. The integral is the volume of the compact open times the
value of the height multiplier at the origin times the ambient value, with no
corrections. -/
def FullParabolicStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → Finite (t.grade v d) →
    ∀ {Y : Inherited t S W v₀ e P} {Z : Residual t v}
      (J : Y.Parabolic R q) (U : Y.At Z) (n : rationalPoints Y.C.G),
    n ∈ Y.base.model.integralPoints →
    ∀ (χ : t.flat e R → ℂ) (φ : t.grade v d → ℂ),
      J.Expands U n χ φ ((U.volume : ℂ) * χ 0) (fun j : Fin 0 => j.elim0)

/-- Waldspurger C, Lemma 5.4, from the radical measures, the special Levi
bases, the descent of §5.3, the height law and the case of the whole group. -/
theorem inheritedParabolic_of_inputs (hA : FaceAverageStatement.{i,x,y,r,u,u',w})
    (hM : RadicalMeasureStatement.{i,x,y,r,u,u',w})
    (hB : LeviBaseStatement.{i,x,y,r,u}) (hB' : LeviBaseStatement.{i,x,y,r,u'})
    (hH : HeightLawStatement.{i,x,y,r,u,u',w})
    (hG : FullParabolicStatement.{i,x,y,r,u,w}) (hG' : FullParabolicStatement.{i,x,y,r,u',w}) :
    InheritedParabolicStatement.{i,x,y,r,u,u',w} := by
  intro D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v v' d N
    hp hr he h₀ hv hv' hd hd' Y Y' Z Z' J J' U U' D₁ D₂ n n' φ ψ hn hn' χ
  by_cases hT : T = R
  · subst hT
    have hvol : U.volume = U'.volume := (hH (T := T) (q := q) hp hr he h₀ hv hd U U').1
    refine ⟨(U.volume : ℂ) * χ 0, 0, fun j => j.elim0, fun h => absurd rfl h,
      fun j => j.elim0, hG hp hr he h₀ hv hd J U n hn.integral χ φ, ?_,
      fun _ _ j => j.elim0⟩
    rw [hvol]
    exact hG' hp hr he h₀ hv hd J' U' n' hn'.integral χ φ
  have hTR : T ⊂ R := J.sub.ssubset_of_ne hT
  have : ∀ p, Finite (t.grade v' p) := fun p => finiteGrade t v' p
  obtain ⟨s, ⟨L⟩, ⟨L'⟩⟩ := Inherited.Parabolic.exists_paired_slices leviParabolics
    leviParabolics hB hB' subsystemTransportStatement subsystemTransportStatement
    subsystemLatticeStatement subsystemLatticeStatement hp hr he h₀ hv' J J' d
  have hs : Finite (s.grade v' d) := finiteGrade s v' d
  obtain ⟨w, c, hw, -, ⟨M⟩, ⟨M'⟩⟩ := hM (d := d) hp hr he h₀ hv' D₁ D₂ J J'
  have hw₀ : ∀ a : T, w (D.datum.root a) = 0 :=
    fun a => (hw ⟨a.val, J.sub a.property⟩).mpr a.property
  obtain ⟨hmean, b, a, ha, ⟨E, hE⟩, ⟨E', hE'⟩, hadm⟩ := hA hp hr he h₀ hv' hd' he h₀ hv' hd' hs
    L L' D₁ D₂ (Inherited.At.Inclusion.refl D₁) (Inherited.At.Inclusion.refl D₂)
    (t.movedTest s J.sub w c χ ψ)
  have hvol : D₁.volume = D₂.volume := (hH (T := T) (q := q) hp hr he h₀ hv' hd' D₁ D₂).1
  have hpos : D₁.volume ≠ 0 := (Inherited.volume_pos D₁).ne'
  have hpos' : D₂.volume ≠ 0 := (Inherited.volume_pos D₂).ne'
  let ψ₀ := J.meanTest D₁ (Inherited.At.Inclusion.refl D₁) (t.movedTest s J.sub w c χ ψ)
  let a₁ : Fin (b + 1) → Correction t S :=
    Fin.cons (Inherited.Parabolic.Slice.correction hTR L.restriction hv' hs J.contains ψ₀
      (D₁.volume : ℂ)) (fun j => (a j).smul (D₁.volume : ℂ))
  refine ⟨0, b + 1, a₁, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact Set.Subset.refl T
    · exact (ha j).subset
  · refine ⟨Fin.cons (L.lower hTR hv' hs ψ₀ (D₁.volume : ℂ))
      (fun j => (E j).smul (D₁.volume : ℂ)), ?_⟩
    intro z hz hz' m hl ml du _
    obtain ⟨h', m', he'⟩ := hE z hz hl ml
    refine ⟨Fin.cons hl h', Fin.cons ml m', ?_⟩
    have hI := M.integral_eq_slice radicalIntegral hw₀ L hn z hz hl ml du χ
      (J.weight_unipotent_mul z hl)
    have hJ : J.integral z hl ml du U n χ φ = (D₁.volume : ℂ) *
        L.integral z hl ml D₁ (Inherited.At.Inclusion.refl D₁) (t.movedTest s J.sub w c χ ψ) := by
      rw [← hI, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos,
        Complex.ofReal_one, one_mul]
    rw [Fin.sum_univ_succ]
    change _ = 0 * _ + ((D₁.volume : ℂ) * (L.lower hTR hv' hs ψ₀ (D₁.volume : ℂ)).value z hl ml +
      ∑ j : Fin b, ((D₁.volume : ℂ) * (a j).coefficient) *
        ((E j).smul (D₁.volume : ℂ)).value z (h' j) (m' j))
    simp only [Inherited.Lower.smul_value, Inherited.Parabolic.Slice.lower_value]
    rw [hJ, ← sub_add_cancel (L.integral z hl ml D₁ (Inherited.At.Inclusion.refl D₁)
      (t.movedTest s J.sub w c χ ψ)) (L.value z hl ml ψ₀), he', zero_mul, zero_add, mul_add,
      Finset.mul_sum]
    simp only [mul_assoc]
    ring
  · refine ⟨Fin.cons (L'.lower hTR hv' hs ψ₀ (D₁.volume : ℂ))
      (fun j => (E' j).smul (D₁.volume : ℂ)), ?_⟩
    intro z hz hz' m hl ml du _
    obtain ⟨h', m', he'⟩ := hE' z hz hl ml
    refine ⟨Fin.cons hl h', Fin.cons ml m', ?_⟩
    have hI := M'.integral_eq_slice radicalIntegral hw₀ L' hn' z hz hl ml du χ
      (J'.weight_unipotent_mul z hl)
    have hJ : J'.integral z hl ml du U' n' χ φ = (D₂.volume : ℂ) *
        L'.integral z hl ml D₂ (Inherited.At.Inclusion.refl D₂)
          (t.movedTest s J.sub w c χ ψ) := by
      rw [← hI, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos',
        Complex.ofReal_one, one_mul]
    rw [Fin.sum_univ_succ]
    change _ = 0 * _ + ((D₁.volume : ℂ) * (L'.lower hTR hv' hs ψ₀ (D₁.volume : ℂ)).value z hl ml +
      ∑ j : Fin b, ((D₁.volume : ℂ) * (a j).coefficient) *
        ((E' j).smul (D₁.volume : ℂ)).value z (h' j) (m' j))
    simp only [Inherited.Lower.smul_value, Inherited.Parabolic.Slice.lower_value]
    have hψ : ψ₀ = J'.meanTest D₂ (Inherited.At.Inclusion.refl D₂) (t.movedTest s J.sub w c χ ψ) :=
      hmean
    rw [hJ, ← hvol, ← sub_add_cancel (L'.integral z hl ml D₂ (Inherited.At.Inclusion.refl D₂)
      (t.movedTest s J.sub w c χ ψ)) (L'.value z hl ml ψ₀), hψ, he', zero_mul, zero_add,
      mul_add, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  · intro h0 h1 j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact L.restriction.admissible h1
    · exact hadm h0 h1 j

end Langlands.Endoscopy.Weighted.Facet
