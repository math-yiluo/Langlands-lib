import Langlands.Covering.KazhdanPatterson.PaddedKPCocycleStatement
import Langlands.Covering.KazhdanPatterson.CoordinateCoverMap
import Langlands.Covering.KazhdanPatterson.PullbackSplittings

/-! # Integral splitting in the padded normalization -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {F A : Type u} [Field F] [CommGroup A] {m : ℕ}
  (hc : (typeASteinbergProjection m F).ker ≤ Subgroup.center (TypeASteinbergGroup m F))
  (ρ : (typeASteinbergProjection m F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)

/-- The cochain of the normalized Bruhat section in the original pushout coordinates. -/
noncomputable def steinbergBruhatSLMapData : NormalizedTwoCocycle.MapData
    (steinbergBruhatSLCocycle hc ρ n hn hA) (steinbergPushoutCocycle hc ρ)
    (MonoidHom.id A) (MonoidHom.id (SpecialLinearGroup (Fin (m + 1)) F)) := by
  let C := steinbergPushoutCocycle hc ρ
  let B := powerBruhatLiftData n (projection_surjective C) hn C.ker_projection_le_center (C.ker_projection_pow n hA)
  exact B.sectionMap.centralPushoutMapData C.kernelCoefficient C.ker_projection_le_center C (MonoidHom.id _)
    (MonoidHom.id _) (fun _ => rfl) (fun k => (C.inl_kernelCoefficient k).symm)

/-- The normalized SL cocycle realizes the same pushout extension. -/
noncomputable def steinbergBruhatSLEquiv : (steinbergBruhatSLCocycle hc ρ n hn hA).Extension ≃*
    (steinbergPushoutCocycle hc ρ).Extension :=
  (steinbergBruhatSLMapData hc ρ n hn hA).toMulEquiv Function.bijective_id Function.bijective_id

@[simp]
theorem steinbergBruhatSLEquiv_right (x : (steinbergBruhatSLCocycle hc ρ n hn hA).Extension) :
    (steinbergBruhatSLEquiv hc ρ n hn hA x).right = x.right := rfl

@[simp]
theorem steinbergBruhatSLEquiv_inl (a : A) :
    steinbergBruhatSLEquiv hc ρ n hn hA (inl (steinbergBruhatSLCocycle hc ρ n hn hA) a) =
      inl (steinbergPushoutCocycle hc ρ) a :=
  (steinbergBruhatSLMapData hc ρ n hn hA).toMonoidHom_inl a

@[simp]
theorem steinbergBruhatSLEquiv_symm_right (x : (steinbergPushoutCocycle hc ρ).Extension) :
    ((steinbergBruhatSLEquiv hc ρ n hn hA).symm x).right = x.right := by
  have h := steinbergBruhatSLEquiv_right hc ρ n hn hA ((steinbergBruhatSLEquiv hc ρ n hn hA).symm x)
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

section Padded

variable {r s : ℕ} (hp : PaddedKPCocycleStatement.{u}) (hr : 0 < r)
  (t : Fin (s + 1) → ℤ) (ht : ∑ i, t i = -1) (O : Subring F)
  (hsmall : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (hbig : (typeASteinbergProjection (r + s) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r + s) F))
  (ρsmall : (typeASteinbergProjection r F).ker →* A) (ρbig : (typeASteinbergProjection (r + s) F).ker →* A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (hTor : Function.Injective (typeATorusQuotientProjection r F))
  (skew : ∀ x y, H x y * H y x = 1)
  (hρsmall : ∀ α x y, ρsmall (typeASteinbergDefect α x y) = H⁻¹ x y)
  (hρbig : ∀ α x y, ρbig (typeASteinbergDefect α x y) = H⁻¹ x y)
  (hmod : paddingExponent t ≡ c [ZMOD (n : ℤ)])
  (S : integralSpecialLinear (r + s + 1) O →* (steinbergPushoutCocycle hbig ρbig).Extension)
  (hS : ∀ x, (S x).right = x.val)

/-- The integral splitting obtained by the full determinant padding, in normalized KP coordinates. -/
noncomputable def paddedKPIntegralSplitting :
    {u : GeneralLinearGroup.integralSubgroup (Fin r) O →* (steinbergKPCocycle hsmall ρsmall n hn hA H c).Extension //
      ∀ x, (u x).right = x.val} := by
  let E := steinbergBruhatSLCocycle hbig ρbig n hn hA
  let e := steinbergBruhatSLEquiv hbig ρbig n hn hA
  let f := determinantPaddingEmbedding (R := F) (r := r) t ht
  let T := e.symm.toMonoidHom.comp S
  have hf : GeneralLinearGroup.integralSubgroup (Fin r) O ≤ (integralSpecialLinear (r + s + 1) O).comap f :=
    fun _ hx => determinantPaddingEmbedding_mem_integral t ht O hx
  have hT (x : integralSpecialLinear (r + s + 1) O) : (T x).right = x.val := by
    change (e.symm (S x)).right = _
    rw [steinbergBruhatSLEquiv_symm_right, hS]
  exact subgroupCocycleSplitting E _ f hf T hT fun g h =>
    (hp hr t ht hsmall hbig ρsmall ρbig n hn hA H c hTor skew hρsmall hρbig hmod g.val h.val).symm

end Padded

/-- Over a complete nontrivially normed field `K` with an open subring `O`, a supplied
homomorphic lift `u` of the full integral subgroup is a split chart, provided a natural number `e`
is nonzero in `K` and `a ^ e = 1` for every `a : A`. Both conditions on `e` are used: the first
makes the `e`-th power map open at the identity. -/
noncomputable def integralCocycleLocalSplitData {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    {r : ℕ} (σ : CentralTwoCocycle (GeneralLinear r K) A) (e : ℕ) (he : (e : K) ≠ 0)
    (hk : ∀ a : A, a ^ e = 1) (O : Subring K) (hO : IsOpen (O : Set K))
    (u : GeneralLinearGroup.integralSubgroup (Fin r) O →* σ.Extension) (hu : ∀ x, (u x).right = x.val) :
    LocalSplitData (projection σ) :=
  LocalSplitData.ofPowerMapOpenAtOne (powerMapOpenAtOne_generalLinear r e he) σ.ker_projection_le_center
    (σ.ker_projection_pow e hk) (GeneralLinearGroup.integralOpenSubgroup (Fin r) O hO) u hu

end Langlands.KazhdanPatterson
