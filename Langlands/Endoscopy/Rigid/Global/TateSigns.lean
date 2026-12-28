import Langlands.Endoscopy.Rigid.Global.TateCoordinates

/-! # Archimedean comparison in the arithmetic Tate diagram -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index.TateTower

open NumberField Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality
open scoped NumberField

universe u

attribute [local instance] quotientIdeleAction localIdeleAction

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) {i j : Index F} (h : i ≤ j)
    (z : InfinitePlace F)

local notation "E" => i.field
local notation "L" => j.field
local notation "V" => Sum.inl z
local notation "w₁" => realPlace ι E z
local notation "w₂" => realPlace ι L z
local notation "P" => quotMap (And.left h)
local notation "p" => quotMap (atPlace_le ι h V)
local notation "Q" => j.level.Quot
local notation "U" => j.Above ι V
local notation "D" => Level.Quot (j.atPlace ι V)
local notation "B" => Level.Quot (i.atPlace ι V)
local notation "J" => IdeleGroup (𝓞 L) L
local notation "R" => aboveSet ι h V (i.liftPlace ι V)

theorem infinite_range {d : D} (hd : d ≠ 1) (g : Gal(L/F)) :
    g ∈ (j.toGal ι V).range ↔ infinitePlaceEquiv g.toRingEquiv w₂ = w₂ := by
  rw [infinitePlaceEquiv_eq_self_iff]
  have he := InfinitePlace.mem_stabilizer_mk_iff (w₂).embedding g
  rw [InfinitePlace.mk_embedding] at he
  rw [he]
  constructor
  · rintro ⟨e, rfl⟩
    by_cases h₁ : e = 1
    · left
      rw [h₁, map_one]
    · exact Or.inr (j.infinite_isConj ι z h₁)
  · rintro (rfl | hc)
    · exact Subgroup.one_mem _
    · exact ⟨d, (j.infinite_isConj ι z hd).ext hc⟩

variable [Algebra i.field j.field] [IsScalarTower F i.field j.field]
    [IsScalarTower i.field j.field (AlgebraicClosure F)]

omit [IsScalarTower F i.field j.field] in
theorem realPlace_comap : (w₂).comap (algebraMap E L) = w₁ := by
  unfold realPlace
  rw [InfinitePlace.comap_mk]
  congr 1
  ext x
  change closureToComplex z (ι.infinite z (algebraMap L (AlgebraicClosure F) (algebraMap E L x))) =
    closureToComplex z (ι.infinite z (algebraMap E (AlgebraicClosure F) x))
  rw [← IsScalarTower.algebraMap_apply E L (AlgebraicClosure F)]

set_option maxHeartbeats 800000 in
theorem sign_product {d : D} (hd : d ≠ 1) (f : U → Q)
    (hf : ∀ b ∈ R, QuotientGroup.mk (f b) = b ∧ P (f b) = 1) :
    ∏ b ∈ R, f b • j.infiniteSign ι z = ideleInclusion (i.infiniteSign ι z) := by
  classical
  apply Units.ext
  apply Prod.ext
  · funext x
    refine congrArg Units.val (coordinate_product ι h V f hf (fun g => infinitePlaceEquiv g.toRingEquiv)
      w₂ x infinitePlaceEquiv_mul (infinite_range ι z hd) (ideleInfiniteCoordinate x)
      (j.infiniteSign ι z) (i.infiniteSign ι z) ?_ ?_ ?_)
    · intro hne
      have he : x.comap (algebraMap E L) = (w₂).comap (algebraMap E L) := by
        rw [realPlace_comap ι z]
        by_contra hn
        apply hne
        apply Units.ext
        rw [ideleInfiniteCoordinate_val, ideleInclusion_val, adeleInclusion_infinite_apply]
        simp [infiniteSign, InfiniteAdeleRing.ofCompletion_apply, hn]
      have := IsGalois.tower_top_of_isGalois F E L
      obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq he.symm
      refine ⟨σ, ?_⟩
      change infinitePlaceEquiv σ.toRingEquiv x = w₂
      rw [infinitePlaceEquiv_eq_inv_smul, ← hσ, inv_smul_smul]
    · intro g hg
      rw [ideleInfiniteCoordinate_relativeIdeleAut_eq_iff]
      apply ideleInfiniteCoordinate_congr hg
      apply Units.ext
      rw [ideleInfiniteCoordinate_val, ideleInfiniteCoordinate_val, ideleInclusion_val,
        adeleInclusion_infinite_apply]
      have he (t : InfinitePlace E) (ht : t = w₁) :
          (i.infiniteSign ι z : AdeleRing (𝓞 E) E).1 t = -1 := by
        subst t
        simp [infiniteSign, InfiniteAdeleRing.ofCompletion_apply]
      rw [he _ (realPlace_comap ι z)]
      simp [infiniteSign, InfiniteAdeleRing.ofCompletion_apply]
    · exact fun g hg => ideleInfiniteCoordinate_relativeIdeleAut_ofCompletion_of_ne g hg _
  · rw [Units.coe_prod, ideleInclusion_val]
    have hs (a : U → AdeleRing (𝓞 L) L) : (∏ b ∈ R, a b).2 = ∏ b ∈ R, (a b).2 :=
      map_prod (MonoidHom.snd _ _) a _
    rw [hs]
    change _ = finiteAdeleInclusion (K := E) («L» := L) 1
    rw [map_one]
    exact Finset.prod_eq_one fun b _ => relativeIdeleAut_finite_eq_one (j.galEquiv (f b))
      (x := j.infiniteSign ι z) rfl


open Classical in
omit [Algebra i.field j.field] [IsScalarTower F i.field j.field]
    [IsScalarTower i.field j.field (AlgebraicClosure F)] in
theorem sign_power {d : D} (hd : d ≠ 1) :
    (j.infiniteSign ι z) ^ multiplicity ι h V =
      (if p d = 1 then 1 else j.infiniteSign ι z) := by
  classical
  unfold multiplicity
  split_ifs with hp
  · have he : fibre (atPlace_le ι h V) 1 = {d, 1} := by
      ext e
      rw [mem_fibre, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro _
        by_cases he : e = 1
        · exact Or.inr he
        · exact Or.inl (j.infinite_eq ι z he hd)
      · rintro (rfl | rfl)
        · exact hp
        · exact map_one _
    rw [he, Finset.card_pair hd, infiniteSign, ← map_pow]
    simp
  · have he : fibre (atPlace_le ι h V) 1 = {1} := by
      ext e
      rw [mem_fibre, Finset.mem_singleton]
      constructor
      · intro he
        by_contra hn
        exact hp ((congrArg p (j.infinite_eq ι z hd hn)).trans he)
      · rintro rfl
        exact map_one _
    rw [he, Finset.card_singleton, pow_one]

set_option maxHeartbeats 800000 in
theorem infinite_comparison : LocalComparison ι h V := by
  classical
  let y (d e : B) : J := if d = 1 ∨ e = 1 then 1 else j.infiniteSign ι z
  refine ⟨y, ?_, fun _ => 1, ?_⟩
  · intro f hf d e
    change (∏ b ∈ R, f b • y d e) = ideleInclusion (i.tateInfinite ι z (d,e))
    by_cases hd : d = 1 ∨ e = 1
    · simp [tateInfinite, y, hd]
    have hs : Function.Surjective p := by
      intro b
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective b
      exact ⟨QuotientGroup.mk σ, rfl⟩
    obtain ⟨a, ha⟩ := hs d
    have hn : a ≠ 1 := fun h₁ => hd (Or.inl (ha.symm.trans (by rw [h₁, map_one])))
    simpa [y, hd, tateInfinite] using sign_product ι h z hn f hf
  · intro d e
    change y (p d) (p e) * 1 = 1 * (d • (1 : J)) * (j.tateInfinite ι z (d,e)) ^ _
    by_cases hd : d = 1
    · simp [hd, y, tateInfinite]
    by_cases he : e = 1
    · simp [he, y, tateInfinite]
    rw [j.infinite_eq ι z he hd, j.tateInfinite_nontrivial ι z hd, sign_power ι h z hd]
    simp [y]

end Langlands.Endoscopy.Rigid.Global.Index.TateTower
