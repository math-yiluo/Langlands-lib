import Langlands.Automorphic.HeckeTwist.SmoothMultiplier
import Langlands.Automorphic.Smooth
import Langlands.Global.GeneralLinearAdjacentSwapStagesTwist

/-! # Restriction and determinant twist in one Levi block

The restriction of a function on the ambient adelic general linear group
to a single block, after right translation, preserves regularity. Twisting the
restriction by a Hecke character composed with determinant also preserves it.
-/

noncomputable section

universe u v w

open scoped Classical Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.Global.GeneralLinearBlockSection

open Automorphic (blockShapeSingleEmbedding)
open Langlands.GeneralLinear (BlockShape)
open GeneralLinearIntertwiningLevi (blockShapeSingleEmbedding_apply_same
  blockShapeSingleEmbedding_apply_of_not_mem blockShapeSingleEmbedding_mem_standardCompact)
open NumberField IsDedekindDomain PrimitiveAdelicHeight

variable {N : ℕ} (D : BlockShape N) (i : Fin D.length)

/-- Applying a ring homomorphism entrywise commutes with the single-block embedding. -/
theorem map_blockShapeSingleEmbedding {A : Type v} {R : Type w} [CommRing A] [CommRing R]
    (f : A →+* R) (x : Langlands.GeneralLinear (D.size i) A) :
    Matrix.GeneralLinearGroup.map f (blockShapeSingleEmbedding D A i x) =
      blockShapeSingleEmbedding D R i (Matrix.GeneralLinearGroup.map f x) := by
  apply Units.ext
  ext a b
  change f (blockShapeSingleEmbedding D A i x a b) =
    blockShapeSingleEmbedding D R i (Matrix.GeneralLinearGroup.map f x) a b
  by_cases h : (∀ z, a ≠ D.index i z) ∨ (∀ z, b ≠ D.index i z)
  · rw [blockShapeSingleEmbedding_apply_of_not_mem _ _ _ _ _ _ h,
      blockShapeSingleEmbedding_apply_of_not_mem _ _ _ _ _ _ h]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  · push Not at h
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
    rw [blockShapeSingleEmbedding_apply_same, blockShapeSingleEmbedding_apply_same]
    rfl

private theorem continuous_blockShapeSingleEmbedding {A : Type v} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (blockShapeSingleEmbedding D A i) := by
  have h := continuous_mulSingle (A := fun j => Langlands.GeneralLinear (D.size j) A) i
  exact (D.leviEmbeddingContinuous A).continuous.comp h

variable {F : Type u} [Field F] [NumberField F]

/-- Restriction to one Levi block after right translation by `k`, multiplied by
the determinant character of `χ` on the block group. -/
def twistedBlockRestriction (χ : HeckeCharacter F) (φ : AdelicGL F N → ℂ)
    (k : AdelicGL F N) (x : AdelicGL F (D.size i)) : ℂ :=
  (χ.adelicDeterminant (D.size i) x : ℂ) * φ (blockShapeSingleEmbedding D (Adeles F) i x * k)

private theorem blockShapeSingleEmbedding_pair (a : InfiniteAdelicGL F (D.size i))
    (b : FiniteAdelicGL F (D.size i)) :
    blockShapeSingleEmbedding D (Adeles F) i (AdelicGL.pair F (D.size i) a b) =
      AdelicGL.pair F N (blockShapeSingleEmbedding D (InfiniteAdeleRing F) i a)
        (blockShapeSingleEmbedding D (FiniteAdeleRing (𝓞 F) F) i b) := by
  apply (AdelicGL.split F N).injective
  apply Prod.ext
  · change AdelicGL.infinite F N _ = AdelicGL.infinite F N _
    rw [AdelicGL.infinite_pair]
    exact (map_blockShapeSingleEmbedding D i
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
      (AdelicGL.pair F _ a b)).trans (congrArg _ (AdelicGL.infinite_pair F _ a b))
  · change AdelicGL.finite F N _ = AdelicGL.finite F N _
    rw [AdelicGL.finite_pair]
    exact (map_blockShapeSingleEmbedding D i
      (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
      (AdelicGL.pair F _ a b)).trans (congrArg _ (AdelicGL.finite_pair F _ a b))

private theorem blockShapeSingleEmbedding_ofFinite (b : FiniteAdelicGL F (D.size i)) :
    blockShapeSingleEmbedding D (Adeles F) i (AdelicGL.ofFinite F (D.size i) b) =
      AdelicGL.ofFinite F N (blockShapeSingleEmbedding D (FiniteAdeleRing (𝓞 F) F) i b) := by
  rw [AdelicGL.ofFinite_eq_pair, AdelicGL.ofFinite_eq_pair, blockShapeSingleEmbedding_pair, map_one]

private theorem contMDiff_blockShapeSingleEmbedding :
    ContMDiff 𝓘(ℝ, ArchimedeanMatrix F (D.size i)) 𝓘(ℝ, ArchimedeanMatrix F N) ∞
      (blockShapeSingleEmbedding D (mixedEmbedding.mixedSpace F) i) := by
  let R := Set.range (fun p : Fin (D.size i) × Fin (D.size i) =>
    (D.index i p.1, D.index i p.2))
  let L : ArchimedeanMatrix F (D.size i) →L[ℝ] ArchimedeanMatrix F N :=
    { toFun := fun M a b => if h : (a, b) ∈ R then M h.choose.1 h.choose.2 else 0
      map_add' := by
        intro X Y
        apply Matrix.ext
        intro a b
        by_cases h : (a, b) ∈ R
        · simp only [dite_eq_left h, Matrix.add_apply]
        · simp only [dite_eq_right h, Matrix.add_apply, add_zero]
      map_smul' := by
        intro c X
        apply Matrix.ext
        intro a b
        by_cases h : (a, b) ∈ R
        · simp only [dite_eq_left h, Matrix.smul_apply, RingHom.id_apply]
        · simp only [dite_eq_right h, Matrix.smul_apply, RingHom.id_apply, smul_zero]
      cont := continuous_matrix fun a b => by
        split
        · exact (continuous_apply _).comp (continuous_apply _)
        · exact continuous_const }
  let C : ArchimedeanMatrix F N :=
    fun a b => if (a, b) ∈ R then 0 else (1 : ArchimedeanMatrix F N) a b
  have hE : ContDiff ℝ ∞ (fun M => L M + C) := L.contDiff.add contDiff_const
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  refine (hE.contMDiff.comp Units.contMDiff_val).congr fun g => ?_
  apply Matrix.ext
  intro a b
  let e := (blockShapeSingleEmbedding D (mixedEmbedding.mixedSpace F) i g).val
  change e a b = (if h : (a, b) ∈ R then g.val h.choose.1 h.choose.2 else 0) +
    (if (a, b) ∈ R then 0 else (1 : ArchimedeanMatrix F N) a b)
  by_cases h : (a, b) ∈ R
  · simp only [dite_eq_left h, ite_eq_left h, add_zero]
    exact (congrArg (fun p : Fin N × Fin N => e p.1 p.2) h.choose_spec.symm).trans
      (blockShapeSingleEmbedding_apply_same D i _ g h.choose.1 h.choose.2)
  · simp only [dite_eq_right h, ite_eq_right h, zero_add]
    refine blockShapeSingleEmbedding_apply_of_not_mem D i _ g a b ?_
    by_contra! h'
    obtain ⟨⟨a', ha⟩, ⟨b', hb⟩⟩ := h'
    exact h ⟨(a', b'), Prod.ext ha.symm hb.symm⟩

set_option maxHeartbeats 600000 in
/-- Restriction and a determinant twist preserve smoothness on each
archimedean slice. -/
theorem twistedBlockRestriction_smooth (χ : HeckeCharacter F) {φ : AdelicGL F N → ℂ}
    (k : AdelicGL F N)
    (hφ : ∀ b : FiniteAdelicGL F N,
      (fun a => φ (AdelicGL.pair F N a b)) ∈ ArchimedeanGL.smoothFunctions F N) :
    ∀ b : FiniteAdelicGL F (D.size i),
      (fun a => twistedBlockRestriction D i χ φ k (AdelicGL.pair F (D.size i) a b)) ∈
        ArchimedeanGL.smoothFunctions F (D.size i) := by
  intro b
  let d := D.size i
  let kinf := archimedeanGLCoordinates F N (AdelicGL.infinite F N k)
  let b' := blockShapeSingleEmbedding D (FiniteAdeleRing (𝓞 F) F) i b * AdelicGL.finite F N k
  let a' : ArchimedeanGL F d → ArchimedeanGL F N :=
    fun a => blockShapeSingleEmbedding D (mixedEmbedding.mixedSpace F) i a * kinf
  have ha' : ContMDiff 𝓘(ℝ, ArchimedeanMatrix F d) 𝓘(ℝ, ArchimedeanMatrix F N) ∞ a' :=
    (contMDiff_blockShapeSingleEmbedding D i).mul contMDiff_const
  have hφ' : ContMDiff 𝓘(ℝ, ArchimedeanMatrix F N) 𝓘(ℝ, ℂ) ∞
      (fun a => φ (AdelicGL.pair F N ((archimedeanGLCoordinates F N).symm a) b')) := hφ b'
  have hcoord (a : ArchimedeanGL F d) :
      blockShapeSingleEmbedding D (InfiniteAdeleRing F) i ((archimedeanGLCoordinates F d).symm a) *
          AdelicGL.infinite F N k = (archimedeanGLCoordinates F N).symm (a' a) := by
    apply (archimedeanGLCoordinates F N).injective
    rw [map_mul, ContinuousMulEquiv.apply_symm_apply]
    have hmap := map_blockShapeSingleEmbedding D i
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom ((archimedeanGLCoordinates F d).symm a)
    change (archimedeanGLCoordinates F N)
        (blockShapeSingleEmbedding D (InfiniteAdeleRing F) i
          ((archimedeanGLCoordinates F d).symm a)) =
      blockShapeSingleEmbedding D (mixedEmbedding.mixedSpace F) i
        ((archimedeanGLCoordinates F d) ((archimedeanGLCoordinates F d).symm a)) at hmap
    rw [hmap, ContinuousMulEquiv.apply_symm_apply]
  have hc := χ.contMDiff_adelicDeterminant_pair d b
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix F d) 𝓘(ℝ, ℂ) ∞
    (fun a => twistedBlockRestriction D i χ φ k
      (AdelicGL.pair F d ((archimedeanGLCoordinates F d).symm a) b))
  refine (contDiff_mul.contMDiff.comp (hc.prodMk_space (hφ'.comp ha'))).congr fun a => ?_
  let z := (archimedeanGLCoordinates F d).symm a
  have hz : blockShapeSingleEmbedding D (Adeles F) i (AdelicGL.pair F d z b) * k =
      AdelicGL.pair F N ((archimedeanGLCoordinates F N).symm (a' a)) b' :=
    (congrArg (· * k) (blockShapeSingleEmbedding_pair D i z b)).trans
      ((AdelicGL.pair_mul_right F N _ _ k).trans (congrArg (fun p => AdelicGL.pair F N p b')
        (hcoord a)))
  exact congrArg (fun x => (χ.adelicDeterminant d (AdelicGL.pair F d z b) : ℂ) * φ x) hz

private theorem twistedBlockRestriction_mul_ofFinite (χ : HeckeCharacter F)
    (φ : AdelicGL F N → ℂ) (k : AdelicGL F N) (d : FiniteAdelicGL F (D.size i))
    (hd : χ.adelicDeterminant (D.size i) (AdelicGL.ofFinite F (D.size i) d) = 1)
    (g : AdelicGL F (D.size i)) :
    twistedBlockRestriction D i χ φ k (g * AdelicGL.ofFinite F (D.size i) d) =
      (χ.adelicDeterminant (D.size i) g : ℂ) *
        φ ((blockShapeSingleEmbedding D (Adeles F) i g * k) *
          AdelicGL.ofFinite F N ((AdelicGL.finite F N k)⁻¹ *
            blockShapeSingleEmbedding D (FiniteAdeleRing (𝓞 F) F) i d *
            AdelicGL.finite F N k)) := by
  have ht := map_mul (χ.adelicDeterminant (D.size i)) g (AdelicGL.ofFinite F (D.size i) d)
  rw [hd, mul_one] at ht
  unfold twistedBlockRestriction
  rw [ht, map_mul, blockShapeSingleEmbedding_ofFinite,
    ← AdelicGL.finite_conjugation F N k]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- Restriction and a determinant twist preserve smoothness under an open
finite adelic subgroup. -/
theorem twistedBlockRestriction_openSubgroup (χ : HeckeCharacter F) {φ : AdelicGL F N → ℂ}
    (k : AdelicGL F N)
    (hφ : ∃ J : OpenSubgroup (FiniteAdelicGL F N),
      ∀ (j : J) (g : AdelicGL F N), φ (g * AdelicGL.ofFinite F N j.val) = φ g) :
    ∃ J : OpenSubgroup (FiniteAdelicGL F (D.size i)),
      ∀ (j : J) (g : AdelicGL F (D.size i)),
        twistedBlockRestriction D i χ φ k (g * AdelicGL.ofFinite F (D.size i) j.val) =
          twistedBlockRestriction D i χ φ k g := by
  obtain ⟨J, hJ⟩ := hφ
  let kf := AdelicGL.finite F N k
  let ι := blockShapeSingleEmbedding D (FiniteAdeleRing (𝓞 F) F) i
  let ρ : FiniteAdelicGL F (D.size i) →* FiniteAdelicGL F N :=
    (MulAut.conj kf⁻¹).toMonoidHom.comp ι
  have hρ : Continuous ρ := by
    change Continuous (fun d : FiniteAdelicGL F (D.size i) => kf⁻¹ * ι d * (kf⁻¹)⁻¹)
    exact (continuous_const.mul
      (continuous_blockShapeSingleEmbedding (A := FiniteAdeleRing (𝓞 F) F) D i)).mul
      continuous_const
  refine ⟨J.comap ρ hρ ⊓ χ.heckeFiniteDeterminantKernel (D.size i), ?_⟩
  intro d g
  have hdJ : ρ d.val ∈ J := d.property.1
  have hdχ : χ.adelicDeterminant (D.size i) (AdelicGL.ofFinite F (D.size i) d.val) = 1 :=
    d.property.2
  have hconj : kf⁻¹ * ι d.val * kf = ρ d.val := by
    change _ = kf⁻¹ * ι d.val * (kf⁻¹)⁻¹
    rw [inv_inv]
  exact (twistedBlockRestriction_mul_ofFinite D i χ φ k d.val hdχ g).trans
    (congrArg (fun a => (χ.adelicDeterminant (D.size i) g : ℂ) * a) (by
      rw [hconj]
      exact hJ ⟨ρ d.val, hdJ⟩ (blockShapeSingleEmbedding D (Adeles F) i g * k)))

/-- Restriction and a determinant twist preserve right finiteness for the
standard maximal compact subgroups when the translation lies in the ambient
standard maximal compact subgroup. -/
theorem twistedBlockRestriction_compactFinite (χ : HeckeCharacter F) {φ : AdelicGL F N → ℂ}
    (k : standardCompact F N)
    (hφ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun c : standardCompact F N => fun g => φ (g * c.val))))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun c : standardCompact F (D.size i) =>
        fun g => twistedBlockRestriction D i χ φ k.val (g * c.val)))) := by
  let L : (AdelicGL F N → ℂ) →ₗ[ℂ] (AdelicGL F (D.size i) → ℂ) :=
    { toFun := fun f => twistedBlockRestriction D i χ f k.val
      map_add' := fun f g => funext fun _ => mul_add _ _ _
      map_smul' := fun a f => funext fun _ => mul_left_comm _ a _ }
  let P := Submodule.span ℂ (Set.range (fun c : standardCompact F N => fun g => φ (g * c.val)))
  let : FiniteDimensional ℂ P := hφ
  let : FiniteDimensional ℂ (P.map L) := inferInstance
  apply FiniteDimensional.of_injective _ (Submodule.inclusion_injective
    (show Submodule.span ℂ _ ≤ P.map L from Submodule.span_le.mpr ?_))
  rintro _ ⟨c, rfl⟩
  let ι := blockShapeSingleEmbedding D (Adeles F) i
  let c' : standardCompact F N :=
    ⟨k.val⁻¹ * ι c.val * k.val, mul_mem
      (mul_mem (inv_mem k.property) (blockShapeSingleEmbedding_mem_standardCompact D i c.property))
      k.property⟩
  have hL : L (fun g => φ (g * c'.val)) ∈ P.map L :=
    Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self c'))
  have hEq : (fun g => twistedBlockRestriction D i χ φ k.val (g * c.val)) =
      (χ.adelicDeterminant (D.size i) c.val : ℂ) • L (fun g => φ (g * c'.val)) := by
    funext g
    change twistedBlockRestriction D i χ φ k.val (g * c.val) =
      (χ.adelicDeterminant (D.size i) c.val : ℂ) *
        twistedBlockRestriction D i χ (fun z => φ (z * c'.val)) k.val g
    have hmove : (ι g * k.val) * c'.val = ι (g * c.val) * k.val := by
      simp [c', map_mul, mul_assoc, ← mul_assoc k.val k.val⁻¹]
    rw [twistedBlockRestriction, twistedBlockRestriction, hmove, map_mul, Units.val_mul]
    ring
  change (fun g => twistedBlockRestriction D i χ φ k.val (g * c.val)) ∈ P.map L
  rw [hEq]
  exact (P.map L).smul_mem _ hL

end Langlands.Global.GeneralLinearBlockSection
