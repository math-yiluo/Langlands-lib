import Langlands.Endoscopy.Real.ProductRealRotationReindex

/-! # The orthogonal sections on the two sign blocks -/

noncomputable section
set_option autoImplicit false
open Matrix Langlands.QuadraticForm
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open Weil.Archimedean TorusCocycle CM Parameter
open EvenOrthogonal (Half)

variable {s t : Shape} {m : ℕ} {χ : RealWeil →* ℤˣ} {f : EllipticLift m χ}
  (hn : s.NO = 2 * (m + 1)) (hj : χ RealWeil.j = (-1 : ℤˣ) ^ (m + 1))
  {ι : Type*} [DecidableEq ι] [Fintype ι] (e : ι ≃ Index s)

/-- The parameter of a block in the ordering of its smaller chamber. -/
def blockSection (b : ι → CircleCocycle) : OrthogonalSection m χ :=
  let M := orthogonalBlock ((chamberOrder hn).trans e.symm) hj
  ⟨M.parameter b,MonoidHom.ext (M.parameter_proj b)⟩

theorem blockSection_eq_composed (hf : IsEllipticLift f) (b : ι → CircleCocycle)
    (ξ : Index s → ℤ) (hb : ∀ i z, (b i).res z = ((ofWeights ξ).corrected (e i)).res z) :
    blockSection hn hj e b = (ofWeights ξ).composed hn hf := by
  let E := (chamberOrder hn).trans e.symm
  let M := orthogonalBlock E hj
  let ψ := (ofWeights ξ).composed hn hf
  apply Subtype.ext
  apply MonoidHom.ext
  intro w
  change M.parameter b w = ψ.val w
  apply M.ext_element
  · rw [M.parameter_proj]
    exact (DFunLike.congr_fun ψ.property w).symm
  rw [M.parameter_matrix]
  change weilMatrix b w = blockMatrix E (ψ.toFull w)
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨v,rfl⟩ := (blockCoordinates E).surjective x
  rw [blockMatrix_apply]
  apply (axisPairs ι).injective
  funext i
  obtain ⟨j,rfl⟩ := E.surjective i
  have he : e (E j) = chamberOrder hn j := e.apply_symm_apply _
  rw [weilMatrix_action, blockCoordinates_pair, blockCoordinates_pair,
    ← pairCoordinates_apply hn, ← pairCoordinates_apply hn, pairCoordinates_action,
    twoDimensionalAction_apply, CircleCocycle.res_neg_one, CircleCocycle.res_star,
    hb, he, corrected_ofWeights]
  cases w.parity <;> simp [pairScale]

/-- Restrict the corrected cocycles themselves before forming the smaller section. -/
def restrictedSection (p : ι → Index t) (ξ : Index t → ℤ) : OrthogonalSection m χ :=
  blockSection hn hj e ((ofWeights ξ).corrected ∘ p)

theorem restrictedSection_eq_composed (hf : IsEllipticLift f) (p : ι → Index t) (ξ : Index t → ℤ) :
    restrictedSection hn hj e p ξ = (ofWeights (ξ ∘ p ∘ e.symm)).composed hn hf := by
  apply blockSection_eq_composed hn hj e hf
  intro i z
  simp only [Function.comp_apply,corrected_ofWeights,Equiv.symm_apply_apply]

variable {u : Index t → ℤˣ} {G : Type*} [Group G]

theorem blockParameter_pos (e : Pos u ≃ Index s) (Q : BlockModel (Neg u) G)
    (ξ : Index t → ℤ) (w : RealWeil) :
    (blockParameter (orthogonalBlock ((chamberOrder hn).trans e.symm) hj) Q
      (ofWeights ξ).corrected w).val.1 =
      (restrictedSection hn hj e Subtype.val ξ).val w := rfl

theorem blockParameter_neg (e : Neg u ≃ Index s) (P : BlockModel (Pos u) G)
    (ξ : Index t → ℤ) (w : RealWeil) :
    (blockParameter P (orthogonalBlock ((chamberOrder hn).trans e.symm) hj)
      (ofWeights ξ).corrected w).val.2 =
      (restrictedSection hn hj e Subtype.val ξ).val w := rfl

theorem emptyBlock_parameter [IsEmpty ι] (b : ι → CircleCocycle) :
    (emptyBlock ι).parameter b = MonoidHom.id RealWeil :=
  MonoidHom.ext ((emptyBlock ι).parameter_proj b)

universe r
variable {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {l : t.I → ℕ} {C : Chamber t l} {B : Chamber s k} (p : ι → Index t) (a : Move t)

/-- Inherit the ambient signs in chamber order, retaining the sign even at weight zero. -/
def restrictedMove (e : ι ≃ Index s) (p : ι → Index t) (a : Move t) : Move s :=
  (Equiv.refl _,a.2 ∘ p ∘ e.symm)

omit [DecidableEq ι] [Fintype ι] in
theorem exponent_restrictedMove (hk : C.weight ∘ p = B.weight ∘ e) :
    B.exponent (restrictedMove e p a) = C.exponent (unpermuted a) ∘ p ∘ e.symm := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  have h : C.weight (p j) = B.weight (e j) := congrFun hk j
  simp [Chamber.exponent,restrictedMove,unpermuted,h]

theorem restrictedSection_chamber (hf : IsEllipticLift f) (hk : C.weight ∘ p = B.weight ∘ e) :
    restrictedSection hn hj e p (C.exponent (unpermuted a)) =
      (ofWeights (B.exponent (restrictedMove e p a))).composed hn hf := by
  rw [restrictedSection_eq_composed hn hj e hf, exponent_restrictedMove e p a hk]

theorem restrictedSection_oriented (hk : C.weight ∘ p = B.weight ∘ e) :
    OrientedSpectrum (restrictedSection hn hj e p (C.exponent (unpermuted a)))
      (B.exponent (restrictedMove e p a)) := by
  obtain ⟨f,hf,_,_⟩ := realTorusLift m χ hj
  rw [restrictedSection_chamber hn hj e p a hf hk,OrientedSpectrum.iff_factors hn hf]
  refine ⟨1,fun w => ?_⟩
  rw [map_one,one_mul,mul_one]
  rfl

theorem restrictedSection_matches (hk : C.weight ∘ p = B.weight ∘ e) (hx : Discrete D x k) :
    MatchesOrthogonal x (restrictedSection hn hj e p (C.exponent (unpermuted a))) := by
  obtain ⟨f,hf,_,_⟩ := realTorusLift m χ hj
  rw [restrictedSection_chamber hn hj e p a hf hk]
  exact weights_match hn hf hx (B.signedSpectrum hx _)

theorem restrictedSection_parity (hk : C.weight ∘ p = B.weight ∘ e) (hx : Discrete D x k)
    (v : Move s) :
    let ψ := restrictedSection hn hj e p (C.exponent (unpermuted a))
    OrientedSpectrum ψ (B.exponent v) ↔ flips (restrictedMove e p a) = flips v ∨ ψ.Stable :=
  (restrictedSection_oriented hn hj e p a hk).iff_parity
    (restrictedSection_matches hn hj e p a hk hx) hx v

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
