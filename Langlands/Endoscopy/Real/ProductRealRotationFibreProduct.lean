import Langlands.Endoscopy.Real.ProductRealRotationBlockGroup
import Langlands.Endoscopy.Real.ProductRealRotationExtension
import Langlands.Endoscopy.Real.ProductRealRotationParameter

/-! # The embedding of two orthogonal blocks over a common real Weil group -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open Weil.Archimedean TorusCocycle
open EvenOrthogonal (dual)

variable {G H : Type*} [Group G] [Group H]

/-- The fibre product for the two projections to the Weil group. -/
noncomputable def commonWeil {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : BlockModel ι G) (Q : BlockModel κ H) : Subgroup (G × H) where
  carrier := {x | P.proj x.1 = Q.proj x.2}
  one_mem' := (map_one P.proj).trans (map_one Q.proj).symm
  mul_mem' {x y} hx hy := by
    change P.proj (x.1 * y.1) = Q.proj (x.2 * y.2)
    rw [map_mul, map_mul, show P.proj x.1 = Q.proj x.2 from hx,
      show P.proj y.1 = Q.proj y.2 from hy]
  inv_mem' {x} hx := by
    change P.proj x.1⁻¹ = Q.proj x.2⁻¹
    rw [map_inv, map_inv, show P.proj x.1 = Q.proj x.2 from hx]

variable {s : Shape} {m : ℕ} (hn : s.NO = 2 * (m + 1)) {u : Index s → ℤˣ}
  {χ : RealWeil →* ℤˣ} {f : EllipticLift m χ} (hf : IsEllipticLift f)
  (P : BlockModel (Pos u) G) (Q : BlockModel (Neg u) H)

private theorem common_mem (x : commonWeil P Q) :
    assemble u (P.matrix x.val.1,Q.matrix x.val.2) ∈ blockFibre u (P.proj x.val.1) := by
  apply Set.mem_image_of_mem
  refine ⟨P.mem _,?_⟩
  rw [show P.proj x.val.1 = Q.proj x.val.2 from x.property]
  exact Q.mem _

include hf in
private theorem lift_common (x : commonWeil P Q) :
    ∃ y : extension hn χ u, y.val.right = P.proj x.val.1 ∧
      lMatrix hn χ y.val = assemble u (P.matrix x.val.1,Q.matrix x.val.2) :=
  ((extension_fibre hn u hf _ _).mp (common_mem P Q x)).exists

private noncomputable def liftPair (x : commonWeil P Q) : extension hn χ u :=
  (lift_common hn hf P Q x).choose

private theorem liftPair_proj (x : commonWeil P Q) :
    (liftPair hn hf P Q x).val.right = P.proj x.val.1 :=
  (lift_common hn hf P Q x).choose_spec.1

private theorem liftPair_matrix (x : commonWeil P Q) :
    lMatrix hn χ (liftPair hn hf P Q x).val = assemble u (P.matrix x.val.1,Q.matrix x.val.2) :=
  (lift_common hn hf P Q x).choose_spec.2

private theorem liftPair_mul (x y : commonWeil P Q) :
    liftPair hn hf P Q (x*y) = liftPair hn hf P Q x * liftPair hn hf P Q y := by
  apply Subtype.ext
  apply lMatrix_ext hn χ
  · rw [Subgroup.coe_mul, SemidirectProduct.mul_right, liftPair_proj, liftPair_proj,
      liftPair_proj, Subgroup.coe_mul, Prod.fst_mul, map_mul]
  · rw [Subgroup.coe_mul, map_mul, liftPair_matrix, liftPair_matrix, liftPair_matrix,
      assemble_mul, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]
    rfl

private theorem liftPair_bijective : Function.Bijective (liftPair hn hf P Q) := by
  constructor
  · intro x y h
    have hr : P.proj x.val.1 = P.proj y.val.1 := by rw [← liftPair_proj hn hf P Q, h, liftPair_proj]
    have hm : (P.matrix x.val.1,Q.matrix x.val.2) = (P.matrix y.val.1,Q.matrix y.val.2) := by
      apply assemble_injective u
      rw [← liftPair_matrix hn hf P Q, h, liftPair_matrix]
    have hr' : Q.proj x.val.2 = Q.proj y.val.2 :=
      (show P.proj x.val.1 = Q.proj x.val.2 from x.property).symm.trans (hr.trans y.property)
    exact Subtype.ext (Prod.ext (P.ext_element hr (congrArg Prod.fst hm))
      (Q.ext_element hr' (congrArg Prod.snd hm)))
  · intro z
    have hm : lMatrix hn χ z.val ∈ blockFibre u z.val.right := z.property
    obtain ⟨⟨A,B⟩,⟨ha,hb⟩,hz⟩ := hm
    obtain ⟨a,⟨ha₁,ha₂⟩,_⟩ := P.lift _ A ha
    obtain ⟨b,⟨hb₁,hb₂⟩,_⟩ := Q.lift _ B hb
    let x : commonWeil P Q := ⟨(a,b),ha₁.trans hb₁.symm⟩
    refine ⟨x,Subtype.ext (lMatrix_ext hn χ ((liftPair_proj hn hf P Q x).trans ha₁) ?_)⟩
    rw [liftPair_matrix]
    change assemble u (P.matrix a,Q.matrix b) = _
    rw [ha₂,hb₂,hz]

/-- The two block groups over the same Weil coordinate give the whole orthogonal extension. -/
noncomputable def blockEquiv : commonWeil P Q ≃* extension hn χ u :=
  MulEquiv.ofBijective (MonoidHom.mk' (liftPair hn hf P Q) (liftPair_mul hn hf P Q))
    (liftPair_bijective hn hf P Q)

/-- The embedding into the ambient orthogonal L-group. -/
noncomputable def blockEmbedding :
    commonWeil P Q →* dual m ⋊[EvenOrthogonal.twist m χ] RealWeil :=
  (extension hn χ u).subtype.comp (blockEquiv hn hf P Q).toMonoidHom

theorem blockEmbedding_injective : Function.Injective (blockEmbedding hn hf P Q) :=
  Subtype.val_injective.comp (blockEquiv hn hf P Q).injective

theorem blockEmbedding_proj (x : commonWeil P Q) :
    (blockEmbedding hn hf P Q x).right = P.proj x.val.1 := liftPair_proj hn hf P Q x

theorem blockEmbedding_matrix (x : commonWeil P Q) :
    lMatrix hn χ (blockEmbedding hn hf P Q x) = assemble u (P.matrix x.val.1,Q.matrix x.val.2) :=
  liftPair_matrix hn hf P Q x

theorem blockEmbedding_range : (blockEmbedding hn hf P Q).range = extension hn χ u := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (blockEquiv hn hf P Q x).property
  · intro hy
    obtain ⟨x,hx⟩ := (blockEquiv hn hf P Q).surjective ⟨y,hy⟩
    exact ⟨x,congrArg Subtype.val hx⟩

theorem blockEmbedding_unique (ρ : commonWeil P Q →* dual m ⋊[EvenOrthogonal.twist m χ] RealWeil)
    (hr : ∀ x, (ρ x).right = P.proj x.val.1)
    (hm : ∀ x, lMatrix hn χ (ρ x) = assemble u (P.matrix x.val.1,Q.matrix x.val.2)) :
    ρ = blockEmbedding hn hf P Q := by
  refine MonoidHom.ext fun x => lMatrix_ext hn χ ?_ ?_
  · rw [hr, blockEmbedding_proj]
  · rw [hm, blockEmbedding_matrix]

/-- The pair of parameters obtained by restricting the corrected planes to the two signs. -/
noncomputable def blockParameter (b : Index s → CircleCocycle) : RealWeil →* commonWeil P Q :=
  ((P.parameter (fun i : Pos u => b i)).prod (Q.parameter (fun i : Neg u => b i))).codRestrict _
    (fun w => (P.parameter_proj _ w).trans (Q.parameter_proj _ w).symm)

theorem blockEmbedding_parameter (e : Index s → ℤ) :
    (blockEmbedding hn hf P Q).comp (blockParameter P Q (ofWeights e).corrected) =
      ((ofWeights e).composed hn hf).val := by
  apply MonoidHom.ext
  intro w
  change blockEmbedding hn hf P Q (blockParameter P Q (ofWeights e).corrected w) =
    (extensionSection hn u hf e w).val
  apply lMatrix_ext hn χ
  · rw [blockEmbedding_proj, extensionSection_right]
    exact P.parameter_proj _ w
  · rw [blockEmbedding_matrix, extensionSection_matrix]
    let b := (ofWeights e).corrected
    change assemble u (P.matrix (P.parameter (fun i : Pos u => b i) w),
      Q.matrix (Q.parameter (fun i : Neg u => b i) w)) = _
    rw [P.parameter_matrix, Q.parameter_matrix, assemble_weilAction]

variable {φ : OrthogonalSection m χ} {e : Index s → ℤ}

/-- One conjugator identifies the parameter and its dual centralizer for all choices of
the two sign blocks and all their standard coordinate models. -/
theorem simultaneous_factorization (ho : OrientedSpectrum φ e)
    (he : Function.Injective (Int.natAbs ∘ e)) :
    ∃ (g : dual m) (E : PairSigns m ≃* φ.dualCentralizer),
      (∀ t, (E t).val = g⁻¹ * dualSigns hf t * g) ∧
      ∀ (t : PairSigns m) {G H : Type*} [Group G] [Group H]
        (P : BlockModel (Pos (chamberSigns hn t)) G)
        (Q : BlockModel (Neg (chamberSigns hn t)) H),
        (∀ w, SemidirectProduct.inl g * φ.val w =
          blockEmbedding hn hf P Q (blockParameter P Q (ofWeights e).corrected w) *
            SemidirectProduct.inl g) ∧
        ∀ x, SemidirectProduct.inl (g * (E t).val * g⁻¹) * blockEmbedding hn hf P Q x =
          blockEmbedding hn hf P Q x * SemidirectProduct.inl (g * (E t).val * g⁻¹) := by
  obtain ⟨g,E,hg,hE⟩ := parameter_signs he hn hf ho
  refine ⟨g,E,hE,?_⟩
  intro t G H _ _ P Q
  constructor
  · intro w
    have hw := DFunLike.congr_fun (blockEmbedding_parameter hn hf P Q e) w
    rw [MonoidHom.comp_apply] at hw
    rw [hw]
    apply lMatrix_ext hn χ
    · have hφ : (φ.val w).right = w := DFunLike.congr_fun φ.property w
      have hψ : (((ofWeights e).composed hn hf).val w).right = w :=
        DFunLike.congr_fun ((ofWeights e).composed hn hf).property w
      simp [hφ,hψ]
    · rw [map_mul, map_mul, lMatrix_inl]
      change dualMatrix hn g * fullMatrix hn (φ.toFull w) =
        fullMatrix hn (((ofWeights e).composed hn hf).toFull w) * _
      rw [fullMatrix_composed, hg]
  · intro x
    rw [hE, ← mul_assoc g, mul_inv_cancel_left, mul_inv_cancel_right]
    exact extension_commutes hn hf t (blockEquiv hn hf P Q x).property

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
