import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberWall
import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberFrameProof
import Langlands.Stabilization.Local.WeightedPadic.IntermediateApartmentLeviProof

/-! # The intermediate Levi and the normal line of a common wall -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
  BruhatTits.Cartan GMFamily ApartmentChamberFrame
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace ApartmentChamberWall

section Geometry
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B] {R P Q : Finset B} {a : Submodule ℝ B} {v : a}

/-- A positive combination of two regular points on opposite sides of
one wall, with coefficients chosen to cancel the normal component. -/
theorem commonFace (hp : P ∈ parabolics R a) (hq : Q ∈ parabolics R a)
    (hv : IsAdjacentAlong R a P Q v) : P ∩ Q ∈ faces R a := by
  obtain ⟨p, hpr, rfl⟩ := mem_parabolics_iff.mp hp
  obtain ⟨q, hqr, rfl⟩ := mem_parabolics_iff.mp hq
  let x : a := ⟨p, hpr.1⟩
  let y : a := ⟨q, hqr.1⟩
  have hx := simpleRoot_pos (h := x) hv.1
  have hy : ⟪v, y⟫ < 0 := by
    simpa only [inner_neg_left, neg_pos] using simpleRoot_pos (h := y) hv.2.1
  let z : a := -⟪v, y⟫ • x + ⟪v, x⟫ • y
  have hz : ⟪v, z⟫ = 0 := by
    simp only [z, inner_add_right, real_inner_smul_right]
    ring
  refine mem_faces_iff.mpr ⟨z, z.property, ?_⟩
  ext r
  by_cases hr : r ∈ R
  · have mem (w : a) : r ∈ posSet R w.val ↔ 0 < ⟪restrictedRoot a r, w⟫ := by
      rw [mem_posSet, and_iff_right hr, inner_restrictedRoot_subtype]
    rw [Finset.mem_inter, mem z]
    constructor
    · rintro ⟨h, h'⟩
      exact add_pos (mul_pos (neg_pos.mpr hy) ((mem x).mp h)) (mul_pos hx ((mem y).mp h')) |>.trans_eq
        (by simp only [z, inner_add_right, real_inner_smul_right])
    · intro h
      have hn : ∀ t : ℝ, restrictedRoot a r ≠ t • v := by
        intro t ht
        rw [ht, real_inner_smul_left, hz, mul_zero] at h
        exact lt_irrefl _ h
      have he := hv.2.2 r hr hn
      by_contra! hfail
      have h₁ : ⟪restrictedRoot a r, x⟫ ≤ 0 := le_of_not_gt fun h' => hfail ((mem x).mpr h') (he.mp ((mem x).mpr h'))
      have h₂ : ⟪restrictedRoot a r, y⟫ ≤ 0 := le_of_not_gt fun h' => hfail (he.mpr ((mem y).mpr h')) ((mem y).mpr h')
      simp only [z, inner_add_right, real_inner_smul_right] at h
      exact h.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (neg_pos.mpr hy).le h₁)
        (mul_nonpos_of_nonneg_of_nonpos hx.le h₂))
  · simp [mem_posSet, hr]

/-- Every direction in the Levi flat perpendicular to the wall normal
annihilates all roots vanishing on a point of the common face. -/
theorem in_flat (hR : IsRootSet R) (hp : P ∈ parabolics R a)
    (hv : IsAdjacentAlong R a P Q v) {z : B} (hz : posSet R z = P ∩ Q)
    (y : a) (hy : ⟪v, y⟫ = 0) : y.val ∈ leviSpaceOf R z := by
  obtain ⟨p, hpr, rfl⟩ := mem_parabolics_iff.mp hp
  refine mem_leviSpaceOf_iff.mpr fun r hr hrz => ?_
  have aux (s : B) (hs : s ∈ R) (hsz : ⟪s, z⟫ = 0) (hsp : 0 < ⟪s, p⟫) :
      ⟪s, y.val⟫ = 0 := by
    have h : s ∈ posSet R p := mem_posSet.mpr ⟨hs, hsp⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, restrictedRoot a s = t • v := by
      by_contra! hn
      have h' := Finset.mem_inter.mpr ⟨h, (hv.2.2 s hs hn).mp h⟩
      rw [← hz, mem_posSet, hsz] at h'
      exact lt_irrefl _ h'.2
    rw [← inner_restrictedRoot_subtype, ht, real_inner_smul_left, hy, mul_zero]
  by_cases hn : restrictedRoot a r = 0
  · exact (restrictedRoot_eq_zero_iff_forall_inner _ _).mp hn _ y.property
  rcases lt_or_gt_of_ne (hpr.2 r hr hn) with h|h
  · simpa only [inner_neg_left, neg_eq_zero] using aux (-r) (hR.neg_mem hr)
      (by rw [inner_neg_left, hrz, neg_zero]) (by rw [inner_neg_left, neg_pos]; exact h)
  · exact aux r hr hrz h

end Geometry

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G}
  {t : T.toGrp ⟶ M.G} {n k : ℕ} {A : BasedApartmentAction M.α t}
  {D : RationalApartmentMetric X.α i n} (U : RationalFixedApartment D A.σ k)
  (C : ChamberFrame L U.R (apartmentCenter t U.f))

/-- Restricting characters through the smaller Levi computes evaluation
in the intermediate Levi on the same apartment vector. -/
private theorem restrict_zero {H : GroupScheme (Spec (CommRingCat.of F))}
    {s : T.toGrp ⟶ H} {l : M.G ⟶ H} (hs : t ≫ l = s) {m : rationalPoints M.G}
    (hm : localHeight H (rationalPoints.map l m) = 1) {x : V T}
    (hx : restrictionEvaluation t x = (localHeight M.G m).toAdd) :
    restrictionEvaluation s x = 0 := by
  apply AddMonoidHom.ext
  intro χ
  rw [← hs, eval_comp, hx, localHeight_restrict, hm]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A height trivial in the wall Levi is orthogonal to all vectors of the
Levi flat perpendicular to the normal, hence lies on the normal line. -/
private theorem line (ht : IsMaximalSplitTorus t)
    (horth : ∀ (x : V T) (y : apartmentCenter t U.f),
      ⟪y, C.project (restrictionEvaluation t x)⟫ = ⟪D.e (U.f y.val), D.e x⟫)
    {v : apartmentCenter t U.f}
    {z : apartmentCenter t U.f} {ζ : cocharacterLattice T}
    (hz : U.f z.val = 1 ⊗ₜ[ℤ] ζ)
    (hflat : ∀ y : apartmentCenter t U.f, ⟪v, y⟫ = 0 → y.val ∈ leviSpaceOf U.R z.val)
    (W : IntermediateApartmentLevi i t (L.L.levi ≫ L.L.incl) ζ)
    (m : rationalPoints M.G) (hm : localHeight W.H (rationalPoints.map W.l m) = 1) :
    C.height m ∈ ℝ ∙ v := by
  let : IsAffineHom W.H.X.hom := W.reductive.isAffineHom
  let : Smooth W.H.X.hom := W.reductive.smooth
  let := W.maximal.isSplitSubtorus.mono
  obtain ⟨x, hx⟩ := (centralApartmentPairing t M.D.reductive ht).1.2 (localHeight M.G m).toAdd
  change restrictionEvaluation t x.val = _ at hx
  have hzero := restrict_zero W.torus hm hx
  have hw := invariant D W.j W.ambient
  have hk := ((centralApartmentPairing W.s W.reductive W.maximal).2 D.e hw _).mp hzero
  rw [← Submodule.orthogonal_orthogonal (ℝ ∙ v)]
  intro y hy
  have hy' : ⟪v, y⟫ = 0 := hy v (Submodule.mem_span_singleton_self v)
  have hc : y.val ∈ apartmentCenter W.s U.f := by
    rw [center_eq_leviSpaceOf U W.ambient ζ W.represents hz]
    exact hflat y hy'
  rw [ChamberFrame.height, ← hx, horth]
  exact hk _ hc

end ApartmentChamberWall

open ApartmentChamberWall

set_option backward.isDefEq.respectTransparency false in
/-- Use an integral cocharacter of the common face to construct the wall. -/
theorem apartmentChamberWall : ApartmentChamberWallStatement := by
  intro F _ _ _ _ X M L T i t ht h A n k D U C horth hfaces P Q v hv ξ hξ hj
  obtain ⟨z, ζ, hz, hpos, hc, hζ, _, hs⟩ := hfaces (commonFace P.property Q.property hv)
  have hext := leviApartmentExtension L.L t ht A
  dsimp only at hext
  rw [h] at hext
  obtain ⟨hi, ⟨B, hB, _⟩, _⟩ := hext
  obtain ⟨W⟩ := intermediateApartmentLevi t _ X.D.reductive hi h ζ hc
  let : IsAffineHom W.H.X.hom := W.reductive.isAffineHom
  let δ := X.α ≪≫ X.G.innerIso B.g
  have hδ : i ≫ δ.hom = CommGroupScheme.groupHom A.σ.hom ≫ i := by
    rw [← hB]
    exact B.compat
  have hfix : (CommGroupScheme.groupHom ζ ≫ i) ≫ δ.hom = CommGroupScheme.groupHom ζ ≫ i := by
    rw [Category.assoc, hδ, ← Category.assoc]
    change CommGroupScheme.groupHom (ζ ≫ A.σ.hom) ≫ i = _
    rw [hζ]
  obtain ⟨e, he⟩ := W.action δ hfix
  have act : W.s ≫ e.hom = CommGroupScheme.groupHom A.σ.hom ≫ W.s := by
    apply W.represents.hom_ext
    rw [Category.assoc, he, ← Category.assoc, W.ambient, hδ, Category.assoc, W.ambient]
  exact ⟨⟨ζ, hs, W.H, W.j, W.l, W.s, W.represents, W.inner ξ hj, W.comp, W.torus,
    W.ambient, A.σ, e, A.g, act, A.compat, hξ,
    line U C ht horth hz (in_flat U.roots P.property hv hpos) W⟩⟩

end Langlands.Stabilization.Local.WeightedPadic
