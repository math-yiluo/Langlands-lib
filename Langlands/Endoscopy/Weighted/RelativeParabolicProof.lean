import Langlands.Endoscopy.Weighted.RelativeParabolic
import Langlands.Endoscopy.Weighted.UnitRestrictionProof
import Langlands.Endoscopy.Weighted.ParabolicIntegralProof
import Langlands.Endoscopy.Weighted.LeviControlProof
import Langlands.Endoscopy.Weighted.InnerOrbitProof
import Langlands.Endoscopy.Weighted.CentralizerWeight
import Langlands.LinearAlgebra.GMFamiliesFaces

/-! # A parabolic contribution with separate compact subgroups: proof

The theorem `relativeParabolic` proves `RelativeParabolicStatement`. The
integrand on the inner quotient is the integrand of an orbit on the
centralizer whose test is the ambient test conjugated by the outer
representative and whose weight is the relative weight. That orbit is
parabolic: `parabolicIntegral` gives the restricted test on the Levi, and
`OnFace` with restriction to the chambers above the centralizer face
factors the relative weight. Its integrands are integrable by
`leviControl`, applied with the compact open subgroup of the elements `k`
of `C.κ` with `g⁻¹ * j k * g` in the ambient compact open subgroup.
The three properties of the relative weight that are used (choice of
chambers, translation invariance and restriction to the chambers above the
centralizer face) are proved here from `exists_parabolic_posSet_subset`,
`retainedTranslation` and `union_mem_parabolics`. -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal
namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe t m e u v d y w z r s₀ r₀

section Weights
open Classical

variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chosen chamber above a face is a chamber containing the face. -/
private theorem chamberAbove_mem {R Q : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (hQ : Q ∈ faces R a) : chamberAbove R a Q ∈ parabolics R a ∧ Q ⊆ chamberAbove R a Q := by
  unfold chamberAbove
  apply Classical.epsilon_spec (p := fun P => P ∈ parabolics R a ∧ Q ⊆ P)
  obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.mp hQ).2
  exact exists_parabolic_posSet_subset hR hx

/-- Compatible translations of the two height systems leave the relative
weight unchanged. -/
private theorem relativeWeight_translate {R' R : Finset E} {b a : Submodule ℝ E}
    (hR' : IsRootSet R') (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Q V : Finset E} (hQ : Q ∈ faces R' b) (hV : V ∈ faces R a) {K K' : Finset E → b}
    {H H' : Finset E → a} (hH : IsPositiveOrthogonalSet R a (-H))
    (hH' : IsPositiveOrthogonalSet R a (-H')) (d : a)
    (hs : ∀ S ∈ parabolics R a, H' S = d + H S)
    (hp : ∀ P ∈ parabolics R' b, K' P = b.orthogonalProjectionOnto (d : E) + K P)
    {Ω : Type} [Fintype Ω] (α : Ω → E) (t : Ω → ℝ) (f : E → ℂ) :
    relativeWeight R' R b a K' H' α t Q V f = relativeWeight R' R b a K H α t Q V f := by
  have hp' : (faceSpace R' b Q).starProjection (b.starProjection (d : E)) =
      (faceSpace R' b Q).starProjection (d : E) :=
    congrArg (fun g : E →L[ℝ] E => g (d : E))
      (Submodule.starProjection_comp_starProjection_of_le (faceSpace_le Q))
  have eq : relativeChange R' R b a K' H' Q V = relativeChange R' R b a K H Q V := by
    unfold relativeChange
    rw [hs _ (chamberAbove_mem hR hV).1, hp _ (chamberAbove_mem hR' hQ).1, Submodule.coe_add,
      Submodule.coe_add, map_sub, map_sub, map_add, map_add,
      show (b.orthogonalProjectionOnto (d : E) : E) = b.starProjection (d : E) from rfl,
      hp', add_sub_add_left_eq_sub]
  unfold relativeWeight
  rw [retainedTranslation E R a hR ha V hV H H' hH hH' ⟨d, hs⟩ Ω α t, eq]

/-- The relative weight only depends on the centralizer heights at the
chambers above the centralizer face. -/
private theorem relativeWeight_restrict {R' R : Finset E} {b a : Submodule ℝ E}
    (hR : IsRootSet R) (Q : Finset E) {V : Finset E} (hV : V ∈ faces R a)
    (K : Finset E → b) {H H₀ : Finset E → a} (h : ∀ S ∈ parabolics R a, V ⊆ S → H S = H₀ S)
    {Ω : Type} [Fintype Ω] (α : Ω → E) (t : Ω → ℝ) (f : E → ℂ) :
    relativeWeight R' R b a K H α t Q V f =
      retainedWeight R a H₀ α t V * f (relativeChange R' R b a K H₀ Q V) := by
  obtain ⟨hS, hs⟩ := chamberAbove_mem hR hV
  have hw : retainedWeight R a H α t V = retainedWeight R a H₀ α t V := by
    unfold retainedWeight twistedWeight
    apply congrArg (Filter.limUnder _)
    funext Λ
    unfold cM
    refine Finset.sum_congr rfl fun S hS' => ?_
    simp only [heightFamily, modified,
      h _ (union_mem_parabolics hR hV hS') Finset.subset_union_left]
  rw [relativeWeight, hw, relativeChange, h _ hS hs, relativeChange]

end Weights

/-- MW II.1.5: the contribution of a pair of faces to the relative weight on
the inner quotient is, in general position near one, a generically integrable
parabolic term. -/
theorem relativeParabolic : RelativeParabolicStatement.{t,m,e,u,v,d,y,w,z,r,s₀,r₀} := by
  intro F _ _ _ _ I _ S G _ _ _ X _ _ B U D _ _ _ _ _ _ _ _ Y _ _ BD Z A j E _ _ _ R' R b a C P incl
    hB hj hcl hconj ht hk hA hR' hR ha Q hQ V hV Ω _ α t N _ _ _ _ _ _ _ _ Y₀ _ _ B₀ A₀ J W₀ ω
    hface hu hw hcov hnear g f
  obtain ⟨hP,hp⟩ := chamberAbove_mem hR' hQ
  obtain ⟨hS,hs⟩ := chamberAbove_mem hR hV
  let π := (faceSpace R' b Q).starProjection
  let c := fun k : J.P.K => f (π (C.K (j k.val * g) (chamberAbove R' b Q) : E))
  let φ := fun y => P.f (B.conj g (incl y))
  let v := fun (h : Torus F I) (x : D) => relativeWeight R' R b a (C.K (j x * g)) (C.H x) α (t h) Q V f
  have hr : ∀ x : G, ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ U.K := by
    intro x
    exact (continuous_const.mul continuous_id).continuousAt.eventually
      (U.isOpen.eventually_mem (show x⁻¹ * x ∈ U.K by simp))
  have hlc : IsLocallyConstant P.ω := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [hr x] with y hy
    have he := hk _ hy
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    exact he.symm
  have hwt : Continuous (fun x => (ω x : ℂ)) :=
    ((hlc.comp_continuous hj).comp (fun z => (z : ℂ))).continuous
  have hc : Continuous c := by
    have hht : IsLocallyConstant C.K := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
      filter_upwards [hr x] with y hy
      simpa only [mul_inv_cancel_left] using C.right x _ hy
    exact ((hht.comp_continuous ((hj.comp continuous_subtype_val).mul (continuous_const (y := g)))).comp
      (fun h => f (π (h (chamberAbove R' b Q) : E)))).continuous
  let map : X ≃ₜ X := {
    toFun := B.conj g
    invFun := B.conj g⁻¹
    left_inv := ParabolicChart.conj_inv_conj B g
    right_inv := fun x => by rw [← B.conj_mul, inv_mul_cancel, ParabolicChart.conj_one]
    continuous_toFun := (ParabolicChart.continuous_conj B hB).comp (continuous_const.prodMk continuous_id)
    continuous_invFun := (ParabolicChart.continuous_conj B hB).comp (continuous_const.prodMk continuous_id) }
  have emb : IsClosedEmbedding (fun y => B.conj g (incl y)) := map.isClosedEmbedding.comp hcl
  have ht' : IsLocallyConstant P.f ∧ HasCompactSupport P.f := by
    rw [ht]
    let L := (fun k => B.left k U.origin) '' (U.K : Set G)
    have hL : IsCompact L := U.isCompact.image (B.chartHomeomorph hB U.origin).continuous
    have ho : IsClopen L := ⟨hL.isClosed, hB.open_left U.origin _ U.isOpen⟩
    exact ⟨(LocallyConstant.indicator (LocallyConstant.const X (1 : ℂ)) ho).isLocallyConstant,
      HasCompactSupport.intro' hL ho.isClosed (fun x hx => Set.indicator_of_notMem hx _)⟩
  let test : SchwartzBruhat Y := ⟨φ, ht'.1.comp_continuous emb.continuous, ht'.2.comp_isClosedEmbedding emb⟩
  have htest := (parabolicIntegral J ω hwt c hc test).1
  let test₀ : SchwartzBruhat Y₀ := ⟨J.compactConstant ω c test, htest.1, htest.2⟩
  have hshift (h) (l : C.M) (x : D) : v h (l.val * x) = v h x := by
    obtain ⟨d,hd,hd'⟩ := C.shift l
    unfold v
    rw [map_mul, mul_assoc]
    exact relativeWeight_translate hR' hR ha hQ hV (C.positive x) (C.positive (l.val * x)) d
      (hd x) (hd' (j x * g)) α (t h) f
  let W : MovingOrbit F I BD A := {
    p := fun h => J.P.j (W₀.p h)
    hp := by
      intro h x hx
      obtain ⟨l,hl⟩ := J.e.surjective ⟨x,hx⟩
      have eq : J.P.i l.val = x := (J.he l).symm.trans (congrArg Subtype.val hl)
      change BD.conj x _ = _
      rw [← eq, J.P.conj_i, show B₀.conj l.val (W₀.p h) = W₀.p h from W₀.hp h l.property]
    ω := ω
    hω := by
      intro l
      obtain ⟨l,rfl⟩ := J.e.surjective l
      rw [J.he]
      have h := W₀.hω l
      rw [hw] at h
      exact h
    f := φ
    v := v
    hv := fun h l => hshift h ⟨l.val, hA l.property⟩
    δ := P.δ }
  have hpar : W.Parabolic.{t,m,e,d,y,w,z} S J.r.ν := by
    refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, Y₀, inferInstance, inferInstance, B₀, A₀, J, {W₀ with f := test₀},
      test, c, rfl, rfl, hwt, hu, hc, rfl, hw, hcov test₀, ?_⟩
    filter_upwards [hnear] with h hh
    refine ⟨rfl, hh.2.2.1, ?_⟩
    intro l n k _ _
    change v h (J.P.i l * (n.val * k.val)) = W₀.v h l * c k
    obtain ⟨hlev,hπ⟩ := hface.2 l n
    obtain ⟨hadd,heq⟩ := hπ _ hP hp
    unfold v
    rw [← mul_assoc, C.innerRight _ _ (hface.1 k.property), map_mul j _ k.val, mul_assoc,
      relativeWeight_restrict hR Q hV _ hlev α (t h) f, hh.2.2.2 l]
    unfold relativeChange
    rw [map_sub, hadd, heq _ hS hs, hlev _ hS hs, add_sub_cancel_left]
  let ρ := (MulAut.conj g⁻¹).toMonoidHom.comp j
  have hρ : Continuous ρ := (continuous_const.mul hj).mul continuous_const
  let O : OpenSubgroup G := ⟨U.K, U.isOpen⟩
  let L := C.κ ⊓ OpenSubgroup.comap ρ hρ O
  have hL : IsCompact (L : Set D) := C.compact.of_isClosed_subset L.isClosed (fun _ h => h.1)
  have hmem (k : D) (h : k ∈ L) : g⁻¹ * j k * g ∈ U.K := by
    have hk' : ρ k ∈ U.K := h.2
    simpa only [ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using hk'
  have hωL : ∀ k ∈ L, ω k = 1 := by
    intro k h
    have eq := hk _ (hmem k h)
    rw [map_mul, map_mul, map_inv, mul_comm (P.ω g)⁻¹, mul_assoc, inv_mul_cancel, mul_one] at eq
    exact eq
  have hφ : ∀ k ∈ L, ∀ y, test (BD.conj k y) = test y := by
    intro k h y
    change P.f (B.conj g (incl (BD.conj k y))) = P.f (B.conj g (incl y))
    rw [ht, hconj, ← B.conj_mul, show j k * g = g * (g⁻¹ * j k * g) by group,
      B.conj_mul, U.test_conj (hmem k h)]
  have hint : ∀ᶠ h in 𝓝[positions F S] 1, W.δ h = P.δ h ∧ Integrable (W.integrand h) J.r.ν := by
    filter_upwards [hnear] with h hh
    refine ⟨rfl, (leviControl hh.2.1).2 (W.hp h) W.hω test (v h) (W.hv h) L hL hωL hφ ?_⟩
    intro l x k hkL
    rw [mul_assoc, hshift]
    unfold v
    rw [C.innerRight _ _ hkL.1, map_mul,
        show j x * j k * g = (j x * g) * (g⁻¹ * j k * g) by group, C.right _ _ (hmem k hkL)]
  refine ⟨W.integrand, ⟨Y, inferInstance, inferInstance, BD, W, hpar, hint, rfl⟩, ?_⟩
  filter_upwards [hnear] with h hh
  funext q
  have he : W.integrand h q = φ (BD.conj q.out (J.P.j (W₀.p h))) * (ω q.out : ℂ) * v h q.out := by
    exact congrArg (W.integrand h) (Quotient.out_eq q).symm
  rw [he]
  unfold relativeIntegrand φ
  rw [hconj, ← B.conj_mul, hh.1]
  rfl

end Langlands.Endoscopy.Weighted.Unramified
