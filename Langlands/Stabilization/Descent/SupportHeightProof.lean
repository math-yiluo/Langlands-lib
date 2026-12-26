import Langlands.Stabilization.Descent.SupportHeight

/-! # Product formula for rational support in MW VI.5.3 (1) -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology

namespace Langlands.Stabilization.Descent

open Global Global.AdelicGroupPoints GroupScheme

universe u

namespace SupportHeight

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  (χ : rationalCharacters G)

lemma localLog_mul (v : Place F) (x y : PlaceGroupPoints F G v) :
    localLog F G χ v (x * y) = localLog F G χ v x + localLog F G χ v y := by
  unfold localLog
  rw [map_mul, characterLog_mul]
  rfl

lemma localLog_compact (v : Place F) (K : Subgroup (PlaceGroupPoints F G v))
    (hK : IsCompact (K : Set (PlaceGroupPoints F G v))) {k : PlaceGroupPoints F G v}
    (hk : k ∈ K) : localLog F G χ v k = 0 := by
  have hc : IsCompact (K.map (ofPlace F G v) : Set (AdelicGroupPoints F G)) := by
    rw [Subgroup.coe_map]
    exact hK.image (continuous_ofPlace F G v)
  unfold localLog
  rw [characterLog_eq_zero_on_compactSubgroup F G _ hc ⟨k, hk, rfl⟩]
  rfl

lemma localLog_twist (θ : G ≅ G) (hχ : characterRestrict θ.hom χ = χ)
    (v : Place F) (g : PlaceGroupPoints F G v) :
    localLog F G χ v (G.affinePointsTarget θ.hom (placeCompletion F v) g) =
      localLog F G χ v g := by
  have hmap : ofPlace F G v (G.affinePointsTarget θ.hom (placeCompletion F v) g) =
      AdelicGroupPoints.map F G G θ.hom (ofPlace F G v g) := by
    apply ext_atPlace F G
    intro w
    rw [atPlace_map]
    by_cases h : w = v
    · subst w
      rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
    · rw [atPlace_ofPlace_of_ne F G v w h, atPlace_ofPlace_of_ne F G v w h, map_one]
  unfold localLog
  rw [hmap, characterLog_map]
  change characterLog F G (ofPlace F G v g) (characterRestrict θ.hom χ) = _
  rw [hχ]

lemma localLog_meets (θ : G ≅ G) (hχ : characterRestrict θ.hom χ = χ)
    (v : Place F) (K : Subgroup (PlaceGroupPoints F G v))
    (hK : IsCompact (K : Set (PlaceGroupPoints F G v))) (ξ x : PlaceGroupPoints F G v)
    (hm : Meets F G θ v K ξ x) : localLog F G χ v x = localLog F G χ v ξ := by
  obtain ⟨g, k, hk, he⟩ := hm
  have ht := congrArg (localLog F G χ v) (mul_inv_eq_iff_eq_mul.mp he)
  rw [localLog_mul, localLog_mul, localLog_mul, localLog_compact F G χ v K hK hk,
    zero_add, localLog_twist F G χ θ hχ, add_comm (localLog F G χ v ξ)] at ht
  exact add_left_cancel ht

lemma completed_finite (V : Finset (Place F)) (K : ∀ v, Subgroup (PlaceGroupPoints F G v))
    (ξ : ∀ v, PlaceGroupPoints F G v) (hK : ∀ v, IsCompact (K v : Set (PlaceGroupPoints F G v)))
    (hξ : ∀ᶠ v in cofinite, ξ v ∈ K v) (x : ∀ v, PlaceGroupPoints F G v) :
    Function.HasFiniteSupport (completed F G χ V ξ x) := by
  change {v | ¬ completed F G χ V ξ x v = 0}.Finite
  apply eventually_cofinite.mp
  filter_upwards [V.eventually_cofinite_notMem, hξ] with v hv hk
  rw [completed, ite_eq_right hv]
  exact localLog_compact F G χ v (K v) (hK v) hk

local instance : DecidableEq (Place F) := Classical.decEq _

lemma eval_truncate (g : AdelicGroupPoints F G) (s : Finset (Place F)) :
    characterLog F G (truncate F G s g) χ =
      ∑ v ∈ s, localLog F G χ v (atPlace F G v g) := by
  induction s using Finset.induction_on with
  | empty => rw [truncate_empty, characterLog_one, Finset.sum_empty]; rfl
  | @insert v s hv ih =>
    rw [truncate_insert F G s g v hv, characterLog_mul, Finset.sum_insert hv, ← ih]
    rfl

lemma eval_completed (g : AdelicGroupPoints F G) (f : Place F → ℝ)
    (hf : (Function.support f).Finite)
    (he : ∀ v, localLog F G χ v (atPlace F G v g) = f v) :
    ∑ᶠ v, f v = characterLog F G g χ := by
  have ht : Tendsto (fun s => characterLog F G (truncate F G s g) χ) atTop
      (𝓝 (characterLog F G g χ)) :=
    ((continuous_characterLog_eval F G χ).tendsto g).comp (tendsto_truncate F G g)
  have hc : (fun _ : Finset (Place F) => ∑ᶠ v, f v) =ᶠ[atTop]
      (fun s => characterLog F G (truncate F G s g) χ) := by
    filter_upwards [eventually_ge_atTop hf.toFinset] with s hs
    rw [eval_truncate, finsum_eq_sum_of_support_subset f (s := s)
      (fun i hi => hs (hf.mem_toFinset.mpr hi))]
    exact Finset.sum_congr rfl fun v _ => (he v).symm
  exact tendsto_nhds_unique ((tendsto_congr' hc).mp tendsto_const_nhds) ht

end SupportHeight

open SupportHeight

theorem supportHeight : SupportHeightStatement.{u} := by
  intro F _ _ G _ θ χ hχ V K ξ hK hξ
  have hf := completed_finite F G χ V K ξ hK hξ
  refine ⟨hf, ?_⟩
  intro γ x hm
  have he : ∀ v, localLog F G χ v (atPlace F G v (rational F G γ)) =
      completed F G χ V ξ x v := by
    intro v
    unfold completed
    split
    · rfl
    · rename_i hv
      exact localLog_meets F G χ θ hχ v (K v) (hK v) (ξ v) (x v) (hm v hv)
  have hz := (characterLog_eq_zero_iff F G (rational F G γ)).mpr
    (rationalNormOne F G γ).property
  unfold height
  rw [eval_completed F G χ (rational F G γ) _ (hf x) he, hz]
  rfl

end Langlands.Stabilization.Descent
