import Langlands.Endoscopy.Rigid.Global.TateFinite
import Langlands.ClassFieldTheory.Global.RealFundamentalClass
import Langlands.ClassFieldTheory.Global.IdeleArchimedean
import Langlands.GaloisCohomology.Global.BrauerSequence.RealComparison

/-! # The infinite-place component of Tate's diagram

For the nontrivial real decomposition group use the factor set whose only
nonidentity value is the single-place sign idèle on the pair of conjugations.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open NumberField Galois GaloisCohomology ClassFieldTheory.Global
open scoped NumberField

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) (v : InfinitePlace F)

local notation "E" => i.field
local notation "w" => realPlace ι E v
local notation "D" => Level.Quot (i.atPlace ι (Sum.inl v))
local notation "δ" => i.toGal ι (Sum.inl v)
local notation "C" => IdeleClassGroup (𝓞 E) E

attribute [local instance] relativeIdeleClassAction localIdeleAction localClassAction

theorem toGal_infinite (σ : Gal(AlgebraicClosure v.Completion/v.Completion)) :
    δ (QuotientGroup.mk σ) = realRestrict ι E v σ := by
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  exact (i.toGal_mk ι (.inl v) σ x).trans
    (AlgEquiv.restrictNormal_commutes (decomp ι (.inl v) σ) E x).symm

theorem infinite_ne_one {d : D} (hd : d ≠ 1) : δ d ≠ 1 :=
  fun h => hd (i.toGal_injective ι (.inl v) (h.trans (map_one δ).symm))

theorem infinite_isConj {d : D} (hd : d ≠ 1) :
    ComplexEmbedding.IsConj (realPlace ι E v).embedding (δ d) := by
  have hs : δ d ∈ MulAction.stabilizer Gal(E/F) w := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective d
    let τ : Gal(AlgebraicClosure v.Completion/v.Completion) := σ
    have hτ : τ ≠ 1 := by
      intro h
      change σ = 1 at h
      exact hd (by rw [h]; rfl)
    rcases v.isReal_or_isComplex with hr | hc
    · have ht := (eq_one_or_eq_closureConj v hr τ).resolve_left hτ
      have he := (i.toGal_infinite ι v τ).trans (congrArg (realRestrict ι E v) ht)
      apply (InfinitePlace.mem_stabilizer_mk_iff (realComplexEmbedding ι E v) _).2
      right
      rw [he]
      ext x
      rw [ComplexEmbedding.conjugate_coe_eq]
      exact (realComplexEmbedding_realRestrict_closureConj ι E v hr x).symm
    · exact (hτ (eq_one_of_isComplex v hc τ)).elim
  have h := (InfinitePlace.mem_stabilizer_mk_iff (realPlace ι E v).embedding (δ d))
  rw [InfinitePlace.mk_embedding] at h
  exact (h.mp hs).resolve_left (i.infinite_ne_one ι v hd)

theorem infinite_eq {d e : D} (hd : d ≠ 1) (he : e ≠ 1) : d = e :=
  i.toGal_injective ι (.inl v) ((i.infinite_isConj ι v hd).ext (i.infinite_isConj ι v he))

theorem infinite_sq (d : D) : d * d = 1 := by
  by_cases hd : d = 1
  · simp [hd]
  · exact (congrArg (· * d) (i.infinite_eq ι v hd (inv_ne_one.mpr hd))).trans (inv_mul_cancel d)

/-- The idèle with coordinate minus one at the chosen infinite place and one elsewhere. -/
def infiniteSign : IdeleGroup (𝓞 E) E := IdeleGroup.ofCompletion (𝓞 E) E w (-1)

theorem infiniteSign_fixed (d : D) : d • i.infiniteSign ι v = i.infiniteSign ι v := by
  by_cases hd : d = 1
  · rw [hd, one_smul]
  have hc := i.infinite_isConj ι v hd
  have hw := (infinitePlaceEquiv_eq_self_iff (δ d) w).mpr (mem_stabilizer_of_isConj hc)
  change relativeIdeleAut F E (δ d) (i.infiniteSign ι v) = _
  rw [infiniteSign, relativeIdeleAut_ofCompletion_of_eq hw]
  apply congrArg (IdeleGroup.ofCompletion (𝓞 E) E w)
  apply Units.ext
  apply (InfinitePlace.Completion.extensionEmbedding w).injective
  rw [extensionEmbedding_ideleInfiniteCoordinate_of_isConj hc,
    ideleInfiniteCoordinate_ofCompletion_self]
  simp

open Classical in
/-- The archimedean factor set, trivial on the trivial decomposition group. -/
def tateInfinite : i.LocalIdeleCocycle ι (.inl v) where
  toFun p := if p.1 = 1 ∨ p.2 = 1 then 1 else i.infiniteSign ι v
  normalized := by simp
  cocycle d e f := by
    by_cases hd : d = 1
    · simp [hd]
    by_cases he : e = 1
    · simp [he]
    by_cases hf : f = 1
    · simp [hf]
    rw [← i.infinite_eq ι v hd he, ← i.infinite_eq ι v hd hf]
    simp [i.infinite_sq ι v d, hd, infiniteSign_fixed]

open Classical in
theorem tateInfinite_nontrivial {d : D} (hd : d ≠ 1) :
    i.tateInfinite ι v (d, d) = i.infiniteSign ι v := by simp [tateInfinite, hd]

theorem tateInfinite_compatible (hr : RealFundamentalClassStatement.{u})
    (hv : Sum.inl v ∈ i.places) :
    (restrictGlobal (ι := ι) (i := i) ⟨.inl v, hv⟩ i.tateGlobal).cohomologyClass =
      (projectLocal (ι := ι) (i := i) ⟨.inl v, hv⟩ (i.tateInfinite ι v)).cohomologyClass := by
  classical
  have h (d : D) (hd : d ≠ 1) : ∃ b : C,
      i.classMap (i.infiniteSign ι v) = b * (d • b) * i.tateGlobal (δ d, δ d) :=
    hr tateFamily tateFamily_spec.1 tateFamily_spec.2.1 F E w (δ d)
      (i.infinite_isConj ι v hd) (i.infinite_ne_one ι v hd) i.tateGlobal i.tateGlobal_spec
  let a (d : D) : C := if hd : d = 1 then 1 else (h d hd).choose
  have ha : a 1 = 1 := by simp [a]
  symm
  refine NormalizedTwoCocycle.cohomologyClass_eq_of_cochain _ _ a ?_
  intro d e
  change i.classMap (i.tateInfinite ι v (d, e)) * a (d * e) =
    a d * (d • a e) * i.tateGlobal (δ d, δ e)
  by_cases hd : d = 1
  · simp only [hd, NormalizedTwoCocycle.one_left, map_one, ha, one_mul, one_smul]
    exact (mul_one (1 * a e)).symm
  by_cases he : e = 1
  · simp only [he, NormalizedTwoCocycle.one_right, map_one, ha, smul_one, mul_one]
    exact mul_comm 1 (a d)
  rw [← i.infinite_eq ι v hd he, i.infinite_sq ι v d, ha, tateInfinite_nontrivial ι i v hd]
  refine (mul_one (i.classMap (i.infiniteSign ι v))).trans ?_
  have had : a d = (h d hd).choose := by simp [a, hd]
  rw [had]
  exact (h d hd).choose_spec

end Langlands.Endoscopy.Rigid.Global.Index
