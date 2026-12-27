import Langlands.Endoscopy.Real.ProductRealRotationComponent
import Langlands.Endoscopy.Real.OrthogonalBlockExistenceProof
import Langlands.Weil.CommutingSemisimplicityProof

/-! # Independence of the dual conjugator for an oriented exponent -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open Weil.Archimedean Packet Multiplicative TorusCocycle CM
open EvenOrthogonal (dual)

variable {s : Shape} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {f : EllipticLift m χ} {hn : s.NO = 2 * (m + 1)} {hf : IsEllipticLift f} {e : Index s → ℤ}

/-- A single conjugator into the elliptic composition, together with its action on signs. -/
structure Presentation (hn : s.NO = 2 * (m + 1)) (hf : IsEllipticLift f)
    (φ : OrthogonalSection m χ) (e : Index s → ℤ) where
  g : dual m
  E : PairSigns m ≃* φ.dualCentralizer
  transport (w : RealWeil) : SemidirectProduct.inl g * φ.val w =
    ((ofWeights e).composed hn hf).val w * SemidirectProduct.inl g
  signs (t : PairSigns m) : (E t).val = g⁻¹ * dualSigns hf t * g

namespace Presentation

theorem nonempty (hn : s.NO = 2 * (m + 1)) (hf : IsEllipticLift f)
    (ho : OrientedSpectrum φ e) (he : Function.Injective (Int.natAbs ∘ e)) :
    Nonempty (Presentation hn hf φ e) := by
  obtain ⟨g,E,hg,hE⟩ := parameter_signs he hn hf ho
  refine ⟨⟨g,E,?_,hE⟩⟩
  intro w
  apply lMatrix_ext hn χ
  · have hφ : (φ.val w).right = w := DFunLike.congr_fun φ.property w
    have hψ : (((ofWeights e).composed hn hf).val w).right = w :=
      DFunLike.congr_fun ((ofWeights e).composed hn hf).property w
    simp [hφ,hψ]
  · rw [map_mul, map_mul, lMatrix_inl]
    change dualMatrix hn g * fullMatrix hn (φ.toFull w) =
      fullMatrix hn (((ofWeights e).composed hn hf).toFull w) * _
    rw [fullMatrix_composed, hg]

variable (S : Presentation hn hf φ e)

include S in
theorem finite : Finite φ.dualCentralizer := Finite.of_surjective _ S.E.surjective

include S in
theorem comm (y z : φ.dualCentralizer) : y.val * z.val = z.val * y.val := by
  obtain ⟨t,rfl⟩ := S.E.surjective y
  obtain ⟨u,rfl⟩ := S.E.surjective z
  exact congrArg Subtype.val (show S.E t * S.E u = S.E u * S.E t by
    rw [← map_mul, ← map_mul, mul_comm t u])

/-- Every conjugator realizing this same oriented factorization gives the same signs. -/
theorem signs_of_transport {g : dual m} (hg : ∀ w, SemidirectProduct.inl g * φ.val w =
    ((ofWeights e).composed hn hf).val w * SemidirectProduct.inl g) (t : PairSigns m) :
    (S.E t).val = g⁻¹ * dualSigns hf t * g := by
  have h : S.g⁻¹ * g ∈ φ.dualCentralizer := by
    rw [OrthogonalSection.dualCentralizer, Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
      Set.forall_mem_range]
    intro w
    rw [map_mul, map_inv]
    apply mul_left_cancel (a := SemidirectProduct.inl S.g)
    rw [← mul_assoc, S.transport, mul_assoc, mul_inv_cancel_left, ← mul_assoc,
      mul_inv_cancel_left, hg]
  have hc := S.comm (S.E t) ⟨_,h⟩
  change (S.E t).val * (S.g⁻¹ * g) = S.g⁻¹ * g * (S.E t).val at hc
  rw [S.signs] at hc ⊢
  calc
    _ = g⁻¹ * (S.g * (S.g⁻¹ * g * (S.g⁻¹ * dualSigns hf t * S.g))) := by group
    _ = _ := by rw [← hc]; group

theorem unique_signs (T : Presentation hn hf φ e) : S.E = T.E := by
  apply MulEquiv.ext
  intro t
  exact Subtype.ext ((S.signs_of_transport T.transport t).trans (T.signs t).symm)

set_option maxHeartbeats 600000 in
/-- Apply the two-block construction directly to an element of the parameter centralizer. -/
theorem factorization (y : φ.dualCentralizer) {G H : Type*} [Group G] [Group H]
    (P : BlockModel (Pos (chamberSigns hn (S.E.symm y))) G)
    (Q : BlockModel (Neg (chamberSigns hn (S.E.symm y))) H) :
    (∀ w, SemidirectProduct.inl S.g * φ.val w =
      blockEmbedding hn hf P Q (blockParameter P Q (ofWeights e).corrected w) *
        SemidirectProduct.inl S.g) ∧
    ∀ x, SemidirectProduct.inl (S.g * y.val * S.g⁻¹) * blockEmbedding hn hf P Q x =
      blockEmbedding hn hf P Q x * SemidirectProduct.inl (S.g * y.val * S.g⁻¹) := by
  constructor
  · intro w
    have hw := DFunLike.congr_fun (blockEmbedding_parameter hn hf P Q e) w
    rw [MonoidHom.comp_apply] at hw
    rw [hw, S.transport]
  · intro x
    have hs := S.signs (S.E.symm y)
    rw [S.E.apply_symm_apply] at hs
    have heq : S.g * y.val * S.g⁻¹ = dualSigns hf (S.E.symm y) := by
      rw [hs, ← mul_assoc S.g, mul_inv_cancel_left, mul_inv_cancel_right]
    simp only [heq]
    exact extension_commutes hn hf (S.E.symm y) (blockEquiv hn hf P Q x).property

end Presentation

/-- Construct the determinant square even when the full determinant is trivial. -/
theorem projection_nonempty {n : ℕ} {ρ : RealWeil →* EvenOrthogonal.full m (1 : ℂˣ)}
    (L : OrthogonalBlocks ρ (Fin n)) : Nonempty (RealPacketProjection L) := by
  obtain ⟨hz,σ,p,p₀,hσ,hp,hp₀,hcoord,hval,hsquare,hcomp,_⟩ := orthogonalBlockQuotient ρ L
  obtain ⟨A,hA⟩ := (evenComparison L.family hz).1
  let κ : Multiplicative (L.family.SOEven hz) ≃* (evenProjection L.family hz).ker :=
    A.toAddEquiv.toMultiplicative
  have hκ (x) : (κ (ofAdd x)).val = ofAdd (L.family.evenMap hz x) := congrArg ofAdd (hA x)
  exact ⟨⟨hz,σ,p,p₀,κ,hσ,hp,hp₀,hval,hcoord,hκ,
    fun g => (hκ (p₀ g).toAdd).trans (hsquare g),hcomp⟩⟩

variable {x : RealSum} {k : s.I → ℕ} {D : RealData s}

/-- For a discrete matching sum the oriented spectrum supplies both the presentation and
an orthogonal decomposition with the packet projections. -/
theorem exists_presentation (hn : s.NO = 2 * (m + 1)) (hf : IsEllipticLift f)
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (ho : OrientedSpectrum φ e) :
    Nonempty (Presentation hn hf φ e) ∧
    ∃ (n : ℕ) (L : OrthogonalBlocks φ.toFull (Fin n)), Nonempty (RealPacketProjection L) := by
  obtain ⟨S⟩ := Presentation.nonempty hn hf ho (ho.signed h hx).1
  obtain ⟨n,⟨L⟩⟩ := (orthogonalBlockExistence.realWeil orthogonalSection
    commutingSemisimplicity φ h.1).mp S.finite
  exact ⟨⟨S⟩,n,L,projection_nonempty L⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
