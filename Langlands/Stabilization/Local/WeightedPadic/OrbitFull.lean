import Langlands.Stabilization.Local.WeightedPadic.OrbitPosition
import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.GroupScheme.Rational.SubgroupIntersectionBaseChangeProperties

/-! # Full-dimensional intersections are leading -/
noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances InducedSections
attribute [local instance] Weighted.twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M L N H : SourceSpace F}
    (C : SourceLevi M L) (D : SourceLevi M N) (z : rationalPoints M.G)

local notation "G₀" => rationalPoints M.G
local notation "L₀" => rationalPoints L.G
local notation "α₀" => rationalPoints.mapEquiv M.α
local notation "β₀" => rationalPoints.mapEquiv L.α

open Langlands.AlgebraicGeometry.PointTopology
open private Separation.originLevi from Langlands.Stabilization.Local.WeightedPadic.SourceJacquetActionProof

local notation "N₀" => rationalPoints N.G
local notation "ι" => C.L.chart.i
local notation "κ" => D.L.chart.i

private theorem absorb_limit {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (J : Subgroup G) (hJ : IsClosed (J : Set G)) (p m c u : G) (hm : m ∈ J)
    (hu : p = m * u) (hmc : Commute m c) (hc : ∀ n : ℕ, p⁻¹ * c^n * p * (c^n)⁻¹ ∈ J)
    (hlim : Tendsto (fun n : ℕ => c^n * u * (c^n)⁻¹) atTop (𝓝 (1 : G))) : p ∈ J := by
  have hv : p⁻¹ * m * 1 ∈ J := by
    apply hJ.mem_of_tendsto ((tendsto_const_nhds (x := p⁻¹ * m)).mul hlim)
    filter_upwards with n
    change p⁻¹ * m * (c^n * u * (c^n)⁻¹) ∈ J
    rw [← mul_assoc, ← mul_assoc, mul_assoc p⁻¹, (hmc.pow_right n).eq,
      ← mul_assoc, mul_assoc _ m, ← hu]
    exact hc n
  rwa [mul_one, Subgroup.mul_mem_cancel_right _ hm, Subgroup.inv_mem_iff] at hv

open GroupScheme.Dynamic BruhatTits.DynamicUnipotentContainment in
private theorem contracting (m : L₀) (a : C.L.chart.U) :
    ∃ c : G₀, (∃ l, ι l = c) ∧ Commute (ι m) c ∧
      Tendsto (fun n : ℕ => c^n * a.val * (c^n)⁻¹) atTop (𝓝 (1 : G₀)) := by
  obtain ⟨ψ, _, _, hP⟩ := C.L.exists_invariantCocharacter
  let χ := ψ ≫ C.L.levi ≫ C.L.incl
  have h := range_comp_radical_eq_unipotent_of_reductive C.L.reductive χ C.L.incl hP
    C.L.radical C.L.unipotent.1
  have hU : C.L.chart.U = unipotentPoints χ := C.L.range.trans
    (congrArg (fun H : SubgroupFunctor M.G => H.carrier (Over.mk (𝟙 _))) h)
  have hm : (centralizer χ).carrier (Over.mk (𝟙 _)) = pointImage (C.L.levi ≫ C.L.incl) :=
    congrArg (fun H : SubgroupFunctor M.G => H.carrier (Over.mk (𝟙 _)))
      (C.L.rational.centralizer_eq_of_dynamicParabolic C.L.reductive ψ hP)
  obtain ⟨t, ht⟩ := exists_unit_tendsto_pow_zero (F := F)
  refine ⟨cocharPoint χ t, ?_, ?_, ?_⟩
  · have hc := cocharPoint_mem_centralizer χ t
    rw [hm] at hc
    obtain ⟨l, hl⟩ := hc
    exact ⟨l, (C.L.points l).trans hl⟩
  · refine commute_cocharPoint χ ?_ t
    rw [hm, C.L.points]
    exact ⟨m, rfl⟩
  · let u : unipotentPoints χ := ⟨a.val, hU ▸ a.property⟩
    have htend := (tendsto_cocharPoint_pow_conj χ t ht u).comp
      (tendsto_id.prodMk (tendsto_const_nhds (x := u)))
    exact htend.congr (fun n => rfl)

/-- A closed subgroup containing a Levi and its conjugate by a parabolic
element contains that element. Contract its radical component. -/
private theorem absorb (p : parabolic C) (J : Subgroup G₀) (hJ : IsClosed (J : Set G₀))
    (hi : ∀ l, ι l ∈ J) (hp : ∀ l, p.val⁻¹ * ι l * p.val ∈ J) : p.val ∈ J := by
  obtain ⟨a, ha⟩ := split C p
  obtain ⟨c, ⟨l, he⟩, hmc, hlim⟩ := contracting C (base C p) a
  refine absorb_limit J hJ p.val (ι (base C p)) c a.val (hi _) ha hmc ?_ hlim
  intro n
  have hn := J.mul_mem (hp (l^n)) (J.inv_mem (hi (l^n)))
  rw [map_pow, he] at hn
  exact hn

private theorem matching_origins {G Y Z : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group Y] [Group Z] (Q P A : Subgroup G)
    (i : Y → G) (j : Z → G) (z t v : G) (α : G ≃* G) (β : Y ≃* Y) (δ₁ : Z ≃* Z)
    (hC : ∀ m, i (β m) * t = t * α (i m)) (hD : ∀ m, j (δ₁ m) * v = v * α (j m))
    (closedP : IsClosed (P : Set G)) (hA : IsClosed (A : Set G))
    (hA' : ∀ g, g ∈ A ↔ ∃ a, j a = g) (hi : ∀ a, j a ∈ P)
    (hQ : ∀ p : Q, ∀ J : Subgroup G, IsClosed (J : Set G) → (∀ l, i l ∈ J) →
      (∀ l, p.val⁻¹ * i l * p.val ∈ J) → p.val ∈ J)
    (hP : ∀ p : P, ∀ J : Subgroup G, IsClosed (J : Set G) → (∀ l, j l ∈ J) →
      (∀ l, p.val⁻¹ * j l * p.val ∈ J) → p.val ∈ J)
    (f : Y ≃* Z) (hf : ∀ l, z * i l = j (f l) * z) (w : Q) (d : P)
    (h : z * w.val * t = d.val * v * α z) : ∃ a, z * t = j a * v * α z := by
  let n := z * t * (v * α z)⁻¹
  let k := z * w.val * z⁻¹
  have hk : k * n = d.val := by
    dsimp only [n, k]
    calc
      _ = z * w.val * t * (v * α z)⁻¹ := by group
      _ = _ := by rw [h]; group
  have hj (l : Y) : z * i l * z⁻¹ = j (f l) := by rw [hf, mul_inv_cancel_right]
  have hn (b : Z) : ∃ a, n⁻¹ * j b * n = j a := by
    obtain ⟨l, rfl⟩ := f.surjective b
    obtain ⟨m, rfl⟩ := (β).surjective l
    refine ⟨δ₁ (f m), ?_⟩
    have h1 : i (β m) * t = t * α (i m) := hC m
    have h2 : j (δ₁ (f m)) * v = v * α (j (f m)) :=
      hD (f m)
    have h3 := congrArg α (hf m)
    rw [map_mul, map_mul] at h3
    have hs : j (f (β m)) * (z * t) = (z * t) * α (i m) := by
      rw [← mul_assoc, ← hf, mul_assoc, h1, mul_assoc]
    have ht : j (δ₁ (f m)) * (v * α z) =
        (v * α z) * α (i m) := by rw [← mul_assoc, h2, mul_assoc, ← h3, mul_assoc]
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    apply mul_right_cancel (b := v * α z)
    have hn' : n * (v * α z) = z * t := inv_mul_cancel_right _ _
    rw [mul_assoc _ n, mul_assoc n _ (v * α z), ht, ← mul_assoc n (v * α z), hn', hs]
  let J := (P).comap (MulAut.conj z).toMonoidHom
  have hJ : IsClosed (J : Set G) := closedP.preimage
    (((continuous_const (y := z)).mul continuous_id).mul_const z⁻¹)
  have hmem (l : Y) : i l ∈ J := by
    change z * i l * z⁻¹ ∈ P
    rw [hj]
    exact hi _
  have hconj (l : Y) : (w⁻¹ : Q).val⁻¹ * i l * (w⁻¹ : Q).val ∈ J := by
    obtain ⟨a, ha⟩ := hn (f l)
    change z * (w.val⁻¹⁻¹ * i l * w.val⁻¹) * z⁻¹ ∈ P
    have he : z * (w.val⁻¹⁻¹ * i l * w.val⁻¹) * z⁻¹ = d.val * j a * d.val⁻¹ := by
      rw [← ha, ← hk, ← hj]
      dsimp only [k]
      group
    rw [he]
    exact (P).mul_mem ((P).mul_mem d.property (hi _))
      ((P).inv_mem d.property)
  have hw := J.inv_mem (hQ w⁻¹ J hJ hmem hconj)
  rw [Subgroup.coe_inv, inv_inv] at hw
  have hk' : k ∈ P := hw
  have hn' : n ∈ P := (Subgroup.mul_mem_cancel_left _ hk').mp (hk.symm ▸ d.property)
  have hi' (a : Z) : j a ∈ A := (hA' _).mpr ⟨a,rfl⟩
  have ha : n ∈ A := hP ⟨n,hn'⟩ A hA hi' (by
    intro b
    obtain ⟨a, he⟩ := hn b
    exact he.symm ▸ hi' a)
  obtain ⟨a, he⟩ := (hA' n).mp ha
  refine ⟨a, ?_⟩
  rw [he, mul_assoc]
  exact (inv_mul_cancel_right _ _).symm

private theorem big_levi (f : L₀ ≃ₜ* N₀) (hf : ∀ l, z * ι l = κ (f l) * z)
    (w : parabolic C) (d : parabolic D) (h : z * w.val * C.L.z = d.val * D.L.z * α₀ z) :
    ∃ a, z * C.L.z = κ a * D.L.z * α₀ z := by
  refine matching_origins (parabolic C) (parabolic D) (pointImage (D.L.levi ≫ D.L.incl))
    (fun l => ι l) (fun a => κ a) z C.L.z D.L.z α₀ β₀ (rationalPoints.mapEquiv N.α)
    (Separation.originLevi C) (Separation.originLevi D)
    (isClosed_pointImage D.L.incl D.L.parabolic.isClosedSubgroup)
    (isClosed_leviPoints D.L.incl D.L.levi D.L.parabolic D.L.rational)
    ?_ (fun a => (embed D a).property) (absorb C) (absorb D) f.toMulEquiv hf w d h
  intro g
  simp only [D.L.points]
  exact Iff.rfl

private theorem conjugates_of_square (e : L.G ≅ N.G)
    (he : e.hom ≫ D.L.levi ≫ D.L.incl = C.L.levi ≫ C.L.incl ≫ (M.G.innerIso z).hom)
    (l : L₀) : z * ι l = κ (rationalPoints.map e.hom l) * z := by
  have h := congrArg (fun f => rationalPoints.map f l) he
  rw [C.L.points, D.L.points]
  symm
  apply (eq_mul_inv_iff_mul_eq).mp
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc] at h ⊢
  rw [comp_innerIso_hom, constantPoint_self] at h
  exact h

/-- If the target intersection Levi is full-dimensional, both intersection
maps are isomorphisms. Their conjugation also identifies the twisted cosets. -/
theorem smaller_of_nonleading (I : Intersection C D z) (hd : Lie.dimension N.G ≤ Lie.dimension L.G)
    (w : parabolic C) (d : parabolic D) (h : z * w.val * C.L.z = d.val * D.L.z * α₀ z)
    (hne : ¬Leading C D (project C D z)) :
    letI := I.hlQ'.isConnectedReductive.isAffineHom
    Lie.dimension I.L' < Lie.dimension L.G := by
  have := I.hlQ'.isConnectedReductive.isAffineHom
  have := I.hlQ'.isConnectedReductive.smooth
  have := I.hl'.isConnectedReductive.isAffineHom
  have := I.hl'.isConnectedReductive.smooth
  have := L.D.reductive.smooth
  have := L.D.reductive.connectedSpace
  have := N.D.reductive.smooth
  have := N.D.reductive.connectedSpace
  by_contra! hle
  have hj : IsIso (I.lQ' ≫ I.q') := by
    by_contra hnj
    exact hle.not_gt (Lie.dimension_lt_of_proper_closedSubgroup _
      (I.hlQ'.isClosedSubgroup.comp I.hq'.isClosedSubgroup) hnj)
  have hk : IsIso (I.l' ≫ I.p') := by
    by_contra hnk
    have hlt := Lie.dimension_lt_of_proper_closedSubgroup _
      (I.hl'.isClosedSubgroup.comp I.hp'.isClosedSubgroup) hnk
    rw [← Lie.dimension_eq_of_iso I.φ] at hlt
    exact (hd.trans hle).not_gt hlt
  let e := (asIso (I.lQ' ≫ I.q')).symm ≪≫ I.φ ≪≫ asIso (I.l' ≫ I.p')
  have he : e.hom ≫ D.L.levi ≫ D.L.incl = C.L.levi ≫ C.L.incl ≫ (M.G.innerIso z).hom := by
    apply (cancel_epi (I.lQ' ≫ I.q')).mp
    simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc]
    rw [← Category.assoc I.lQ', IsIso.hom_inv_id_assoc]
    exact I.φ_comp
  let f : L₀ ≃ₜ* N₀ := {
    toMulEquiv := rationalPoints.mapEquiv e
    continuous_toFun := continuous_rationalPointMap F e.hom.hom.hom
    continuous_invFun := continuous_rationalPointMap F e.inv.hom.hom }
  have hf : ∀ l, z * ι l = κ (f l) * z := conjugates_of_square C D z e he
  obtain ⟨a, ha⟩ := big_levi C D z f hf w d h
  exact hne ⟨z, rfl, ⟨⟨e, f, fun _ => rfl, a, hf, ha⟩⟩⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
