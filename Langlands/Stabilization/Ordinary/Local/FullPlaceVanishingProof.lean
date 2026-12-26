import Langlands.Stabilization.Ordinary.Local.FullPlaceVanishing
import Langlands.Stabilization.Ordinary.Local.FullPlaceInsertionProof
import Langlands.Stabilization.Ordinary.Local.FullPlaceConjugacyProof
import Langlands.Stabilization.Ordinary.Local.TorusNormVanishingProof

/-! # Comparing actual idèle coordinates at three places -/

open CategoryTheory Langlands.Tate Langlands.Global
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory NumberField

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm FundamentalClass

universe u v w

namespace FullPlace

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
  {M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}
  {T : Type v} {R : Type w} [AddCommGroup T] [AddCommGroup R]
  (P Q U : FullPlace M) (t : (M ⊗ D).ρ.invariants ≃+ T)

private theorem read_same (x : (M ⊗ D).ρ.invariants) :
    P.readAt t (insertTensor D P.inclusion x) = t x := by
  apply congrArg t
  apply Subtype.ext
  change ((P.inclusion ⊗ₘ 𝟙 D) ≫ (P.projection ⊗ₘ 𝟙 D)).hom x.val = x.val
  rw [MonoidalCategory.tensorHom_comp_tensorHom, (fullPlaceInsertion F E M P).1,
    Category.id_comp, MonoidalCategory.id_tensorHom_id]
  rfl

private theorem read_other (h : P.w.1 ≠ Q.w.1) (x : (M ⊗ D).ρ.invariants) :
    P.readAt t (insertTensor D Q.inclusion x) = 0 := by
  rw [← map_zero t]
  apply congrArg t
  apply Subtype.ext
  change ((Q.inclusion ⊗ₘ 𝟙 D) ≫ (P.projection ⊗ₘ 𝟙 D)).hom x.val = 0
  rw [MonoidalCategory.tensorHom_comp_tensorHom, (fullPlaceInsertion F E M Q).2.1 P h,
    MonoidalPreadditive.zero_tensor]
  rfl

private theorem read_norm (x : Ideles E) (d : D) :
    P.readAt t (normToInvariants (adelic D) (TorusNorm.pure D x d)) =
      P.localNorm t d (finiteIdeleProjection E P.w.1 x) := by
  let j := P.projection ⊗ₘ 𝟙 D
  have he : j.hom (TorusNorm.pure D x d) = TensorProduct.tmul IntegralScalar.{u}
      (M := M.V) (N := D.V) (P.q.inv.hom (Additive.ofMul (finiteIdeleProjection E P.w.1 x))) d := by
    exact Representation.IntertwiningMap.tensor_apply P.projection.hom
      (Rep.Hom.hom (𝟙 D)) (Additive.ofMul x) d
  unfold localNorm
  apply congrArg t
  apply Subtype.ext
  rw [← he]
  exact congrArg (fun k : adelic D ⟶ (M ⊗ D) => k.hom (TorusNorm.pure D x d)) (Rep.norm_comm j).symm

variable [TopologicalSpace T] {V : Finset (FinitePlace F)} {S : Finset (FinitePlace E)}
  {b : (adelic D).ρ.invariants →+ R}

private theorem continuous_read (hp : P.Retained S t b) (d : D) :
    Continuous (fun x : Ideles E =>
      P.readAt t (normToInvariants (adelic D) (TorusNorm.pure D x d))) := by
  simp only [read_norm]
  exact (hp.2.1 d).comp (finiteIdeleProjection E P.w.1).continuous

private theorem away_read (hp : P.Retained S t b) (x : Ideles E) (hx : away V S x) (d : D) :
    P.readAt t (normToInvariants (adelic D) (TorusNorm.pure D x d)) = 0 := by
  have he : finiteIdeleProjection E P.w.1 x = 1 := Units.ext (hx.2.1 _ hp.1)
  rw [read_norm, he]
  unfold localNorm
  have h0 : P.q.inv.hom (Additive.ofMul (1 : (FiniteCompletion E P.w.1)ˣ)) = 0 :=
    map_zero P.q.inv.hom
  rw [h0, TensorProduct.zero_tmul, map_zero, map_zero]

end FullPlace

/-- A common Tate class supplies the comparison, and projection of a norm
reduces the topological conditions to those on the local coordinates. -/
theorem fullPlaceVanishing : FullPlaceVanishingStatement.{u,v,w} := by
  intro F E _ _ _ _ _ _ _ I c hcompat hi V S M D _ P Q U hq hu hpq hpu hqu
    T R _ _ _ _ _ _ t b hP hQ hU hb ho A B hA hd hn hB hw
  have ins (Z : FullPlace M) := (fullPlaceInsertion F E M Z).2.2 I c hcompat hi
  obtain ⟨a, ha, _⟩ := (ins P).1
  obtain ⟨ht, hf⟩ := (ins P).2 a ha
  have hg := ((ins Q).2 a ((fullPlaceConjugacy F E M P Q hq I hi a).mp ha)).2
  have hh := ((ins U).2 a ((fullPlaceConjugacy F E M P U hu I hi a).mp ha)).2
  let L := P.readThree Q U t b
  have hc (d : D) : Continuous (fun x : Ideles E =>
      L (normToInvariants (adelic D) (TorusNorm.pure D x d))) :=
    (P.continuous_read t hP d).prodMk ((Q.continuous_read t hQ d).prodMk
      ((U.continuous_read t hU d).prodMk (hb d)))
  have hz (x : Ideles E) (hx : away V S x) (d : D) :
      L (normToInvariants (adelic D) (TorusNorm.pure D x d)) = 0 := by
    exact Prod.ext (P.away_read t hP x hx d) (Prod.ext (Q.away_read t hQ x hx d)
      (Prod.ext (U.away_read t hU x hx d) (ho x hx d)))
  refine torusNormVanishing F E V S M D a ht P.inclusion Q.inclusion U.inclusion
    (hf.trans hg.symm) (hf.trans hh.symm) T R L hc hz ?_ A B hA hd hn hB ?_
  · intro y
    obtain ⟨x, rfl⟩ := t.surjective y
    refine ⟨x, ?_, ?_, ?_⟩
    · exact Prod.ext (P.read_same t x) (Prod.ext (Q.read_other P t hpq.symm x)
        (Prod.ext (U.read_other P t hpu.symm x) (hP.2.2 x)))
    · exact Prod.ext (P.read_other Q t hpq x) (Prod.ext (Q.read_same t x)
        (Prod.ext (U.read_other Q t hqu.symm x) (hQ.2.2 x)))
    · exact Prod.ext (P.read_other U t hpu x) (Prod.ext (Q.read_other U t hqu x)
        (Prod.ext (U.read_same t x) (hU.2.2 x)))
  · obtain ⟨y, hy⟩ := hw
    exact ⟨_, torusNormClosure F E V S D _ L hc hz y, hy⟩

end Langlands.Stabilization.Ordinary.Local
