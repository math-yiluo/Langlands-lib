import Langlands.Stabilization.Local.WeightedPadic.FaceCompression
import Langlands.Stabilization.Local.WeightedPadic.FaceEvaluationProof
import Langlands.Stabilization.Local.WeightedPadic.FaceIntertwiningProof
import Langlands.Stabilization.Local.WeightedPadic.FaceLaurentProof

/-! # Cancellation of Haar scales and comparison of the face trace -/

noncomputable section
set_option autoImplicit false
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter WeightedReal.RegularWeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u w r

open private Langlands.Stabilization.Local.WeightedPadic.StageOperators.product_unit from
  Langlands.Stabilization.Local.WeightedPadic.StageCompressionProof
open private Langlands.Stabilization.Local.WeightedPadic.FaceLaurent.shift_continuous from
  Langlands.Stabilization.Local.WeightedPadic.FaceLaurentProof

namespace FaceCompression

variable {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R R' : Finset B} {a : Submodule ℝ B}

private theorem ratio_apply {H V : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (i : H →ₗ[ℂ] V) {c : ℂ}
    {A A' : H →L[ℂ] H} {D D' : V →L[ℂ] V}
    (ha : IsUnit A') (hd : IsUnit D') (h : ∀ x, i (A x) = c • D (i x))
    (h' : ∀ x, i (A' x) = c • D' (i x)) (x : H) :
    i ((A * Ring.inverse A') x) = (D * Ring.inverse D') (i x) := by
  obtain ⟨y, hy⟩ : ∃ y, A' y = x := by
    refine ⟨Ring.inverse A' x, ?_⟩
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ ha) x
  subst x
  rw [h', map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    mul_assoc, Ring.inverse_mul_cancel _ ha, mul_one, mul_assoc, Ring.inverse_mul_cancel _ hd,
    mul_one, h]

private theorem forward_apply {H V K K' : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup K'] [NormedSpace ℂ K'] (i : H →ₗ[ℂ] V) (j : K →ₗ[ℂ] K')
    {c : ℂ} (hc : c ≠ 0) {A A' : H →L[ℂ] K} {D D' : V →L[ℂ] K'}
    (ha : A.IsInvertible) (hd : D.IsInvertible) (h : ∀ x, j (A x) = c • D (i x))
    (h' : ∀ x, j (A' x) = c • D' (i x)) (x : H) :
    i (A.inverse (A' x)) = D.inverse (D' (i x)) := by
  apply hd.injective
  rw [hd.self_apply_inverse]
  rw [← inv_smul_smul₀ hc (D (i (A.inverse (A' x)))), ← h, ha.self_apply_inverse, h',
    inv_smul_smul₀ hc]

private theorem cancel {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {K K' : Finset B → Type}
    [∀ S, NormedAddCommGroup (K S)] [∀ S, NormedSpace ℂ (K S)]
    [∀ S, NormedAddCommGroup (K' S)] [∀ S, NormedSpace ℂ (K' S)]
    {J : ∀ S, StrongDual ℝ a → H →L[ℂ] K S} {O : ∀ S, StrongDual ℝ a → K S →L[ℂ] H}
    {A : ∀ S, StrongDual ℝ a → V →L[ℂ] K' S} {D : ∀ S, StrongDual ℝ a → K' S →L[ℂ] V}
    (h : RegularData R a J O) (h' : RegularData R' a A D)
    {U T : Finset B} (hU : U ∈ parabolics R a) (hT : T ∈ parabolics R' a)
    {Idx : Type} (q : Idx → H →ₗ[ℂ] V) (q' : Idx → K U →ₗ[ℂ] K' T) {c c' : ℂ} (hc : c ≠ 0)
    (hj : ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ k,
      (∀ x, q' k (J U ℓ x) = c • A T ℓ (q k x)) ∧
      (∀ y, q k (O U ℓ y) = c' • D T ℓ (q' k y))) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ k x,
      q k (chamber a J O U ℓ x) = chamber a A D T ℓ (q k x) := by
  have ht : Tendsto (fun ℓ : StrongDual ℝ a => (2 : ℝ)⁻¹ • ℓ) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero, id_eq] using
      (tendsto_id (α := StrongDual ℝ a) (x := 𝓝 0)).const_smul (2 : ℝ)⁻¹
  have hp : ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ k x,
      q k (product a J O U ℓ x) = (c' * c) • product a A D T ℓ (q k x) := by
    filter_upwards [hj] with ℓ hl
    intro k x
    simp only [product, ContinuousLinearMap.comp_apply, (hl k).2, (hl k).1, map_smul, mul_smul]
  filter_upwards [hj, ht.eventually hp, ht.eventually (Langlands.Stabilization.Local.WeightedPadic.StageOperators.product_unit h hU),
    ht.eventually (Langlands.Stabilization.Local.WeightedPadic.StageOperators.product_unit h' hT)] with ℓ hl hp' hu hu'
  intro k x
  have hf := forward_apply (q k) (q' k) hc (h.base U hU).1 (h'.base T hT).1
    (hj.self_of_nhds k).1 (hl k).1 x
  have hr := ratio_apply (q k) hu hu' (hp.self_of_nhds k) (hp' k)
  simp only [chamber, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] at hr hf ⊢
  rw [hr, hf]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X N : SourceSpace F}
  {P P' : SourceLevi X N} {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {d : Weighted.HeightImage N.α ≃+ Γ}
  {C : RationalChambers P d R a} {C' : RationalChambers P' d R a}
  {Z : ↥(leviSpaces R a)} (Y : DescentFace C Z)

private theorem common (C : RationalChambers P d R a) (U T : ↥(parabolics R a)) :
    CommonLevi (C.chart U) (C.chart T) :=
  ⟨(C.inclusions U).trans (C.inclusions T).symm, (C.origins U).trans (C.origins T).symm,
    (C.A.sameCompact U).trans (C.A.sameCompact T).symm⟩

private theorem composite (hC : C'.A.parabolic = C.A.parabolic)
    (U : ↥(parabolics R a)) (T : ↥(parabolics (leviRoots R Y.S) a)) :
    SameComposite (C'.chart U) Y.outer (Y.system.chart T) := by
  constructor
  · change (C'.A.parabolic U).levi ≫ (C'.A.parabolic U).incl =
      ((Y.system.A.parabolic T).levi ≫ (Y.system.A.parabolic T).incl) ≫ Y.outer.L.levi ≫ Y.outer.L.incl
    rw [hC, C.inclusions, Y.composite.1, Y.system.inclusions]
  · intro n
    change (C'.A.parabolic U).chart.j n = Y.outer.L.chart.j ((Y.system.A.parabolic T).chart.j n)
    rw [hC, C.origins, Y.system.origins, Y.composite.2]

private theorem radical (hC : C'.A.parabolic = C.A.parabolic)
    (U : ↥(parabolics R a)) (T : ↥(parabolics (leviRoots R Y.S) a))
    (hu : U.val = Y.S ∪ T.val) : RadicalProduct (C'.chart U) Y.outer (Y.system.chart T) := by
  obtain ⟨W,hw,hr⟩ := Y.chambers T
  have h : W = U := Subtype.ext (hw.trans hu.symm)
  subst W
  intro x
  change x ∈ (C'.A.parabolic U).chart.U ↔ _
  rw [hC]
  exact hr x

private theorem compact (hC : C'.A.parabolic = C.A.parabolic) (U : ↥(parabolics R a)) :
    (C'.chart U).L.chart.K = Y.outer.L.chart.K := by
  change (C'.A.parabolic U).chart.K = _
  rw [hC]
  exact (common C U C.A.base).2.2.trans Y.compact.symm

private theorem restrict (T : ↥(parabolics (leviRoots R Y.S) a)) :
    ∀ y ∈ (Y.system.chart T).L.chart.K, Y.outer.L.chart.i y ∈ Y.outer.L.chart.K := by
  rw [(common Y.system T Y.system.A.base).2.2]
  exact fun y hy => (Y.restrict y).mp hy

private theorem shift_mem (C : RationalChambers P d R a) {s : RealTorus Γ}
    {S : Set (RealTorus Γ)} (ho : IsOpen S) (hs : s ∈ S) :
    ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), s + C.shift ℓ ∈ S := by
  have ht := (continuous_const (y := s) |>.add (Langlands.Stabilization.Local.WeightedPadic.FaceLaurent.shift_continuous C)).continuousAt
    (x := (0 : StrongDual ℝ a))
  exact ht.eventually (ho.eventually_mem (show s + C.shift 0 ∈ S by
    rw [show C.shift 0 = 0 from rfl, add_zero]
    exact hs))

set_option maxHeartbeats 2300000 in
private theorem compare (hi : FaceIntertwiningStatement.{u,w}) : FaceCompressionStatement.{u,w,r} := by
  intro F _ _ _ _ _ X N P D _ _ Γ d B _ _ _ R a C Z Y f
  obtain ⟨J, hJ⟩ := faceEvaluation.{u,w} Y.outer f
  refine ⟨J, fun K => ?_⟩
  obtain ⟨J', hJ'⟩ := hJ K
  refine ⟨J', ?_⟩
  intro hK hΓ hX hM P' C' hb hC he τ s g hg A T hA hT hs ht
  subst K
  have h1 := composite Y hC C'.A.base Y.system.A.base
  have r1 := radical Y hC C'.A.base Y.system.A.base hb
  have k1 := compact Y hC C'.A.base
  have l1 := restrict Y Y.system.A.base
  obtain ⟨q, ev, tr⟩ := hJ' T.level hT d τ h1 r1 A.D.incl T.D.incl A.block.2.1 T.block.2.1
  have eq := tr hK A.block.1 k1 l1 hΓ hX hM s g hg A.U T.U A.factors T.factors
  have hshift : Y.system.shift = C'.shift := by
    unfold RationalChambers.shift
    rw [Y.realize, he]
  have hraw : ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ W ∈ parabolics (leviRoots R Y.S) a,
      A.raw (Y.S ∪ W) ℓ = T.raw W ℓ := by
    rw [eventually_all_finset]
    intro W hW
    let V : ↥(parabolics (leviRoots R Y.S) a) := ⟨W,hW⟩
    obtain ⟨U, hU, -⟩ := Y.chambers V
    have h2 := composite Y hC U V
    have r2 := radical Y hC U V hU
    obtain ⟨fin, i, m, m', I, I', hfi, hI, hI', -, -, hrI, hJI⟩ := A.block.2.2.2.2.2.1 U
    obtain ⟨fin', j, n, n', O, O', hfj, hO, hO', -, -, hrO, hJO⟩ := T.block.2.2.2.2.2.1 V
    let : FiniteDimensional ℂ (A.D.K U.val) := fin
    let : FiniteDimensional ℂ (T.D.K V.val) := fin'
    obtain ⟨q', ev', -⟩ := hJ' T.level hT d τ h2 r2 i j hfi hfj
    obtain ⟨c,hc,hf⟩ := hi h1 h2 r1 r2 (common C' _ U) (common Y.system _ V) k1 l1 hΓ
      A.block.1 T.block.1 A.block.2.1 hfi T.block.2.1 hfj ev ev' hI hO
    have hk : A.level.toSubgroup ≤ (C'.chart U).L.chart.K :=
      A.block.1.trans_eq (common C' C'.A.base U).2.2
    have hl : T.level.toSubgroup ≤ (Y.system.chart V).L.chart.K :=
      T.block.1.trans_eq (common Y.system Y.system.A.base V).2.2
    obtain ⟨c', -, ho⟩ := hi h2 h1 r2 r1 (common C' U _) (common Y.system V _)
      (compact Y hC U) (restrict Y V) hΓ hk hl hfi A.block.2.1 hfj T.block.2.1 ev' ev hI' hO'
    have hcomm : ∀ᶠ ℓ in 𝓝 (0 : StrongDual ℝ a), ∀ k x,
        q k (chamber a (A.D.J s) (A.D.opp s) U.val ℓ x) =
          chamber a (T.D.J s) (T.D.opp s) V.val ℓ (q k x) := by
      apply cancel (A.block.2.2.2.2.2.2.2.2 s hs).1 (T.block.2.2.2.2.2.2.2.2 s ht).1
        U.property V.property q q' (c' := (c' : ℂ)) (show (c : ℂ) ≠ 0 by exact_mod_cast hc.ne')
      filter_upwards [shift_mem C' A.block.2.2.1 hs, shift_mem Y.system T.block.2.2.1 ht]
        with ℓ hℓ hℓ'
      intro k
      rw [(hJI s ℓ).1, (hJI s ℓ).2, (hJO s ℓ).1, (hJO s ℓ).2, hshift]
      rw [hshift] at hℓ'
      exact ⟨hf _ (hrI hℓ).1.1 (hrO hℓ').1.1 k, ho _ (hrI hℓ).2.1 (hrO hℓ').2.1 k⟩
    filter_upwards [hcomm] with ℓ hℓ
    change A.raw (Y.S ∪ V.val) ℓ = T.raw V.val ℓ
    rw [← hU]
    exact eq _ _ hℓ
  refine ⟨hraw, ?_⟩
  have hw := (leviWeights R a C'.A.roots C'.A.flat A.raw (A.raw_germ hs)).2.2.1 Y.S Y.face
  have ht' := T.compares_of_raw (c := fun V => A.raw (Y.S ∪ V)) ht hraw
  exact hw.unique (T.hasWeight_of_compares ht') Y.system.A.roots Y.system.A.flat

end FaceCompression

/-- Compute the face trace after aligning the ambient and inner base chambers. -/
theorem faceCompression : FaceCompressionStatement.{u,w,r} :=
  FaceCompression.compare faceIntertwining

end Langlands.Stabilization.Local.WeightedPadic
