import Langlands.BaseChange.Unitary.SimilitudeFibreOrbitalProduct
import Langlands.BaseChange.Unitary.SimilitudeFullCentralizerTransportProof
import Langlands.BaseChange.Unitary.SimilitudeFullOrbitalMeasuresProof
import Langlands.BaseChange.Unitary.SimilitudeTransportedOrbitalProductProof
import Langlands.BaseChange.Unitary.SimilitudeCentralizerLevelTransportProof
import Langlands.BaseChange.Unitary.SimilitudePointDescent
import Langlands.BaseChange.Unitary.SimilitudeTwistedGramNorm
import Langlands.TraceFormula.PositiveAverageOrbitSupport

/-! # Localizing measured transport and disintegrating a fibre -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 4000000
open Filter
variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]

private local instance : MeasurableSpace (InfiniteAdelicGroupPoints k G) := borel _
private local instance : BorelSpace (InfiniteAdelicGroupPoints k G) := ⟨rfl⟩

set_option quotPrecheck false
set_option hygiene false in local notation "V" => Langlands.Global.FinitePlace k
set_option hygiene false in local notation "X" => AdelicGroupPoints k G
set_option hygiene false in local notation "Y" => AdelicGroupPoints k H
set_option hygiene false in local notation "I₁" => InfiniteAdelicGroupPoints k G
set_option hygiene false in local notation "I₂" => InfiniteAdelicGroupPoints k H
set_option hygiene false in local notation "p" => fun v : V => atPlace k G (Sum.inr v)
set_option hygiene false in local notation "q" => fun v : V => atPlace k H (Sum.inr v)
set_option hygiene false in local notation "Yv" => fun v : V => PlaceGroupPoints k H (Sum.inr v)
set_option hygiene false in local notation "T" => Gm (Spec (CommRingCat.of k))
set_option hygiene false in local notation "X₁" => normOneSubgroup k G
set_option hygiene false in local notation "Y₁" => normOneSubgroup k H
set_option hygiene false in local notation "Xv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
set_option hygiene false in local notation "C[" z "]" => twistedCentralizer (MonoidHom.id _) z
set_option hygiene false in local notation "lift[" v "]" => geometricPointMap (k := k) (F := FiniteCompletion k v) H

open Langlands.QuotientIntegration
section Helpers
variable {k : Type} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]

private theorem self_comm (x : X) (e : C[x] ≃ₜ* C[x])
    (he : SimilitudeFullCentralizerAction (G := G) (H := G) (MonoidHom.id _) (MonoidHom.id _) 1 e)
    (a b : C[x]) : a * b = b * a := by
  have h (c : X) (hc : c⁻¹ * x * c = x) : c⁻¹ * a.val * c = (e a).val := by
    have hm : G.affinePointMap (CommAlgCat.ofHom (AlgHom.id k (Adeles k))) = MonoidHom.id _ :=
      G.affinePointMap_id _
    have hh := he (AlgHom.id k (Adeles k)) c
    simp only [hm, MonoidHom.id_apply, show similitudeOrderedNorm (MonoidHom.id X) 1 x = x from
      by simp [similitudeOrderedNorm]] at hh
    exact hh hc a
  have h1 := h 1 (by simp)
  simp only [inv_one, one_mul, mul_one] at h1
  have hb := h b.val b.property
  rw [← h1, mul_assoc, inv_mul_eq_iff_eq_mul] at hb
  exact Subtype.ext hb

private theorem local_square (j : X →* Y) (Θ : Y →* Y) (l : ℕ)
    (x : X) (y : Y) (e : C[x] ≃ₜ* twistedCentralizer Θ y)
    (he : SimilitudeFullCentralizerAction (G := G) (H := H) j Θ l e)
    (v : V) (θ : Yv v →* Yv v) (jv : Xv v →* Yv v)
    (ht : ∀ z, q v (Θ z) = θ (q v z)) (hj : ∀ z, q v (j z) = jv (p v z))
    (c : H.affinePoints (CommAlgCat.of k (AlgebraicClosure (FiniteCompletion k v))))
    (hc : c⁻¹ * lift[v] (jv (p v x)) * c = lift[v] (similitudeOrderedNorm θ l (q v y)))
    (a : C[x]) : c⁻¹ * lift[v] (jv (p v a.val)) * c = lift[v] (q v (e a).val) := by
  let F := FiniteCompletion k v
  let b := (Algebra.ofId F (AlgebraicClosure F)).restrictScalars k
  let f := adeleProjection k (.inr v)
  have comp (z : Y) : H.affinePointMap (CommAlgCat.ofHom (b.comp f)) z = lift[v] (q v z) :=
    DFunLike.congr_fun (H.affinePointMap_comp (CommAlgCat.ofHom f) (CommAlgCat.ofHom b)) z
  have hn : q v (similitudeOrderedNorm Θ l y) = similitudeOrderedNorm θ l (q v y) :=
    similitudeOrderedNorm_map (q v).toMonoidHom ht l y
  have h := he (b.comp f) c
  simp only [comp, hj, hn] at h
  exact h hc a

private theorem tensor_average [LocallyOfFiniteType H.X.hom] {S : Finset V}
    {W : SimilitudeTensorLevel k H S} (f : SimilitudeTensorTest k H W)
    (i : (T).toGrp ⟶ H) {R : Finset V} (hR : S ⊆ R) (z : Y) :
    (∫ r, f.global (positivePointMap k H T i r * z) ∂similitudeDiagonalHaar k) =
    (∫ r, f.arch (infinite k H (positivePointMap k H T i r) * infinite k H z) ∂similitudeDiagonalHaar k) *
      (∏ v ∈ R, f.atFinite v (q v z)) *
        {w : Y | ∀ v ∉ R, q v w ∈ W.level v}.indicator (fun _ => (1 : ℂ)) z := by
  rw [← integral_mul_const, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with r
  rw [f.tensor, map_mul]
  have hq (v : V) := atPlace_positivePointMap_mul k H T i isSplitTorus_gm v r z
  simp only [Set.indicator, Set.mem_ofPred_eq, hq]
  by_cases hs : ∀ v ∉ S, q v z ∈ W.level v
  · have hr : ∀ v ∉ R, q v z ∈ W.level v := fun v hv => hs v (mt (@hR v) hv)
    rw [ite_eq_left hs, ite_eq_left hr, mul_one]
    congr 1
    apply Finset.prod_subset hR
    intro v _ hv
    rw [f.unitAway v hv, Set.indicator_of_mem (hs v hv)]
    rfl
  rw [ite_eq_right hs, mul_zero]
  by_cases hr : ∀ v ∉ R, q v z ∈ W.level v
  · push Not at hs
    obtain ⟨v, hv, h⟩ := hs
    have hin : v ∈ R := by_contra fun h' => h (hr v h')
    have he : f.atFinite v (q v z) = 0 := by
      rw [f.unitAway v hv, Set.indicator_of_notMem h]
    rw [Finset.prod_eq_zero hin he, mul_zero, zero_mul]
  rw [ite_eq_right hr, mul_zero]

end Helpers

set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency.types true

/-- A single real normalization suffices for the entire family of targets. -/
theorem similitudeFibreOrbitalProduct : SimilitudeFibreOrbitalProduct := by
  intro k _ _ G _ _ i d S U A n x hx
  let := A.centralizerHaar x
  obtain ⟨E, M, _, hE, hM, hMH, _, _, _⟩ := similitudeFullOrbitalMeasures k G i d
    (MonoidHom.id _) (MonoidHom.id _) continuous_id continuous_id (fun _ => rfl) (fun _ => rfl) A x
  obtain ⟨u, _, hu⟩ := similitudeFullCentralizerTransport k G G i i (MonoidHom.id _)
    (MonoidHom.id _) (MonoidHom.id _) 1 d.central (fun _ => rfl) x x _ _ hx E E hE hE
  have hcomm := self_comm (G := G) x.val u hu
  choose mu hmu hprod using fun R : Finset V => similitudeTransportedOrbitalProduct k G U
    (S ∪ R) Finset.subset_union_left x.val M n
  refine ⟨mu, hmu, ?_⟩
  intro H _ _ i' d' W f Θ β θ σ l j J jv ht hb hθ hσ hZ hjZ hβ hplace hinf hjv hj B n' P hP hl y hy htail
  let := d'.rightInvariant
  let := d'.finiteIndex
  let := ambientHaar_isMulRightInvariant k H T i' d'.injective PUnit
    (splitTorus.gmIso (Spec (CommRingCat.of k))) d'.central
  have full (z : Y₁) (hz : P z) :
      ∃ (e : C[x.val] ≃ₜ* twistedCentralizer Θ z.val)
        (N : Measure (twistedCentralizer Θ z.val)) (ν : Measure (LeftQuotient (twistedCentralizer Θ z.val))),
        SimilitudeFullCentralizerAction (G := G) (H := H) j Θ l e ∧ Measure.map e M = N ∧
        N.IsHaarMeasure ∧ ∃ h : N.IsMulRightInvariant, letI := h
        IsCompatible (twistedCentralizer Θ z.val) Measure.haar N ν ∧
        B.value (similitudeCentralAverage k H i' d' f.global) z = twistedOrbitalIntegral Θ z.val ν
          (fun w => ∫ r, f.global (positivePointMap k H T i' r * w) ∂similitudeDiagonalHaar k) := by
    obtain ⟨E', N, ν, hE', hN, hNH, hNR, hν, hv⟩ :=
      similitudeFullOrbitalMeasures k H i' d' Θ β ht hb hZ hβ B z
    obtain ⟨e, he, ha⟩ := similitudeFullCentralizerTransport k G H i i' j Θ β l d'.central hjZ
      x z _ _ (hP z hz) E E' hE hE'
    exact ⟨e, N, ν, ha, by rw [hM, hN]; exact he, hNH, hNR, hν, hv _⟩
  obtain ⟨ey, _, _, hey, _⟩ := full y hy
  have hlevel := similitudeCentralizerLevelTransport k G H U W (MonoidHom.id _) Θ
    (fun _ => MonoidHom.id _) θ continuous_id ht (fun _ _ => rfl) hplace x.val y.val ey (by
      intro v a b
      obtain ⟨ev, c, hc, hcv, _⟩ := hl y hy v
      have h (a : C[x.val]) := local_square (G := G) (H := H) j Θ l x.val y.val ey hey v
        (θ (.inr v)) (jv v) (fun z => hplace z _) (fun z => hjv z v) c hc a
      constructor
      · intro hab
        apply geometricPointMap_injective (F := FiniteCompletion k v) H
        rw [← h a, ← h b, hab]
      intro hab
      have ha (a : C[x.val]) : p v a.val ∈ C[p v x.val] := by
        have h := congrArg (p v) (show a.val⁻¹ * x.val * a.val = x.val from a.property)
        rw [map_mul, map_mul, map_inv] at h
        exact h
      have hv : ev ⟨p v a.val, ha a⟩ = ev ⟨p v b.val, ha b⟩ := by
        apply Subtype.ext
        apply geometricPointMap_injective (F := FiniteCompletion k v) H
        rw [← hcv, ← hcv]
        dsimp only
        rw [h a, h b, hab]
      exact congrArg Subtype.val (ev.injective hv))
  have hbad := eventually_cofinite.mp (htail.and hlevel)
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop hbad.toFinset] with R hS hR
  have hout (v : V) (hv : v ∉ R) := not_not.mp (fun h => hv (hR (hbad.mem_toFinset.mpr h)))
  intro m e c hc he hm z hz hzi hzf
  obtain ⟨ez, N, ν, hez, hN, hNH, hNR, hν, hv⟩ := full z hz
  have hp := hprod R
  rw [Finset.union_eq_right.mpr hS] at hp
  have hcomm' (a b : twistedCentralizer Θ z.val) : a * b = b * a := by
    obtain ⟨a, rfl⟩ := ez.surjective a
    obtain ⟨b, rfl⟩ := ez.surjective b
    rw [← map_mul, ← map_mul, hcomm]
  rw [hv, show (fun w => ∫ r, f.global (positivePointMap k H T i' r * w) ∂similitudeDiagonalHaar k) = _
    from funext (tensor_average f i' hS)]
  have h := hp H W Θ θ σ ht hθ hσ hplace hinf z.val hcomm' (by
    intro v h
    rw [hzf v h]
    exact (hout v h).1) m n' N ν hν ez hN
  refine Eq.trans (h ?_ ?_ ?_ (fun w => ∫ r, f.arch (infinite k H (positivePointMap k H T i' r) * w)
    ∂similitudeDiagonalHaar k) (fun v => f.atFinite v)) ?_
  · intro v hv a
    obtain ⟨_, c', hc', _⟩ := hl y hy v
    have ha := local_square (G := G) (H := H) j Θ l x.val y.val ey hey v (θ (.inr v)) (jv v)
      (fun w => hplace w _) (fun w => hjv w v) c' hc' a
    have hb := local_square (G := G) (H := H) j Θ l x.val z.val ez hez v (θ (.inr v)) (jv v)
      (fun w => hplace w _) (fun w => hjv w v) c' (by rw [hzf v hv]; exact hc') a
    have heq := geometricPointMap_injective (F := FiniteCompletion k v) H (hb.symm.trans ha)
    rw [heq]
    exact (hout v hv).2 a
  · rw [hzi]
    refine ⟨e, hm, ?_⟩
    intro a b hab
    let F := AlgHom.fst k (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)
    have hn : infinite k H (similitudeOrderedNorm Θ l z.val) =
        similitudeOrderedNorm σ l (infinite k H z.val) :=
      similitudeOrderedNorm_map (infinite k H).toMonoidHom hinf l z.val
    have hh := hez F c (by
      change c⁻¹ * infinite k H (j x.val) * c = infinite k H (similitudeOrderedNorm Θ l z.val)
      rw [hn, hj, hzi]; exact hc) a
    change c⁻¹ * infinite k H (j a.val) * c = infinite k H (ez a).val at hh
    rw [← hh, hj, hab, he]
  · intro v _
    obtain ⟨ev, c', hc', he', hm'⟩ := hl z hz v
    refine ⟨ev, hm', ?_⟩
    intro a b hab
    apply geometricPointMap_injective (F := FiniteCompletion k v) H
    rw [← local_square (G := G) (H := H) j Θ l x.val z.val ez hez v (θ (.inr v)) (jv v)
      (fun w => hplace w _) (fun w => hjv w v) c' hc' a, hab, he']
  · rw [hzi]

end Langlands.BaseChange.Unitary
