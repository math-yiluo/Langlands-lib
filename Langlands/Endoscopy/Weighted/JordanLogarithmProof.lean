import Langlands.Endoscopy.Weighted.JordanLogarithm
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.Weighted.PrimeToFixedProof
import Langlands.Endoscopy.Weighted.LocalExponentialProof
import Langlands.GroupScheme.Rational.LocalFieldDensity
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # From the unipotent factor to its logarithm -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u v w

section Action

variable {F : Type u} [Field F] {G D : GroupScheme (Spec (CommRingCat.of F))}
  {X : Type v} {H : Type w} [Group H] {B : TwistedSpace (rationalPoints G) X}
  {i : rationalPoints G →* H} {j : X → H} {ξ : X} {α : Aut G}

private theorem fixed_map {k : D ⟶ G} (hk : IsConnectedFixed α k) (d : rationalPoints D) :
    rationalPoints.map α.asIso.hom (rationalPoints.map k d) = rationalPoints.map k d := by
  obtain ⟨_, C, f, l, hf, _, rfl⟩ := hk
  apply (mem_endomorphismFixedSubgroup α.asIso.hom (rationalPoints.map (l ≫ f) d)).mp
  rw [← hf.2]
  exact SubgroupFunctor.mem_range.mpr ⟨rationalPoints.map l d, by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]⟩

private theorem intertwine [TopologicalSpace (rationalPoints G)] [TopologicalSpace H]
    (r : TwistedRealization B i j) (hα : ∀ x, rationalPoints.map α.asIso.hom x = B.ad ξ x)
    (x : rationalPoints G) (m : ℕ) :
    i (rationalPoints.map (α ^ m).asIso.hom x) * j ξ ^ m = j ξ ^ m * i x := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, one_mul]
    change i (rationalPoints.map (𝟙 G) x) = i x
    rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  | succ m ih =>
    let y := rationalPoints.map (α ^ m).asIso.hom x
    have h : rationalPoints.map (α ^ (m + 1)).asIso.hom x = B.ad ξ y := by
      rw [pow_succ', Aut.mul_asIso, Iso.trans_hom, ← hα]
      simp only [y, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [h, pow_succ', ← mul_assoc, ← r.left, ← B.right_eq_left_ad, r.right,
      mul_assoc, ih, mul_assoc]

private theorem order_action [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [TopologicalSpace (rationalPoints G)] [TopologicalSpace H]
    (hG : IsConnectedReductive G) (r : TwistedRealization B i j)
    (hα : ∀ x, rationalPoints.map α.asIso.hom x = B.ad ξ x) (m : ℕ) (hm : j ξ ^ m = 1) :
    α ^ m = 1 := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ G.X.hom
  apply Aut.ext
  apply Iso.ext
  apply Grp.hom_ext
  apply hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_localField F G)
  intro x
  have hx := intertwine r hα x m
  rw [hm, one_mul, mul_one] at hx
  change rationalPoints.map (α ^ m).asIso.hom x = rationalPoints.map (𝟙 G) x
  simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  exact r.embedding.injective hx

private theorem centralizer_translate {g x : rationalPoints G} (hx : x ∈ B.centralizer ξ) :
    x ∈ B.centralizer (B.left g ξ) ↔ x * g * x⁻¹ = g := by
  rw [B.mem_centralizer_iff_ad_eq, B.ad_left]
  change g * B.ad ξ x * g⁻¹ = x ↔ _
  rw [(B.mem_centralizer_iff_ad_eq ξ x).mp hx, mul_inv_eq_iff_eq_mul,
    mul_inv_eq_iff_eq_mul, eq_comm]

end Action

set_option maxHeartbeats 800000 in
/-- Use the connected fixed group and the local exponential in that group. -/
theorem jordanLogarithmOfFixed (hFixed : PrimeToFixedStatement.{u})
    (hExp : LocalExponentialStatement.{u}) : JordanLogarithmStatement.{u, v, w} := by
  intro F _ _ _ _ _ G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  intro hb X H _ _ B i j r δ ξ g h α hα
  have ha := order_action hG r hα
  obtain ⟨m, hm, hc, ht⟩ := h.finite
  obtain ⟨he, hp⟩ := hFixed F G hG hb α m hm hc (ha m ht)
  refine ⟨ha, he, ?_⟩
  intro D k hk
  obtain ⟨hclosed, hD, hj, _, _, hlift⟩ := hp D k hk
  let : IsAffineHom D.X.hom := hD.isAffineHom
  let : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  let : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
  let := rationalAdjointAction D
  let : Smooth G.X.hom := hG.smooth
  let f := rationalPoints.map k
  have hmap := (exponentialNaturality F G).1 D k
  have hbD := hmap.2.2 inferInstance hclosed hb
  have heD := hExp F D hD hbD
  have hcent (x : rationalPoints D) : f x ∈ B.centralizer ξ := by
    rw [B.mem_centralizer_iff_ad_eq, ← hα]
    exact fixed_map hk x
  have hfg : rationalPoints.map α.asIso.hom g = g := by
    rw [hα]
    apply (B.left_bijective ξ).1
    exact (B.right_eq_left_ad ξ g).symm.trans h.commute
  obtain ⟨d, hd, hdg⟩ := (hlift g h.unipotent).mp hfg
  have unique : ∃! Y, IsSubgroupLog k g Y := by
    obtain ⟨Y, ⟨hY, hey⟩, huy⟩ := heD.2 d hd
    refine ⟨Y, ⟨hY, d, hey, hdg⟩, ?_⟩
    rintro Z ⟨hZ, e, hez, heg⟩
    have he' : e = d := hj.injective (heg.trans hdg.symm)
    exact huy Z ⟨hZ, he' ▸ hez⟩
  refine ⟨hclosed, hD, hj, hbD, hcent, unique, ?_⟩
  rintro Y hY
  obtain ⟨hN, e, heY, heg⟩ := hY
  refine ⟨hmap.1 Y hN, heg ▸ hmap.2.1 Y e heY, ?_⟩
  intro x
  have hconj := (exponentialNaturality F D).2 x Y
  have hN' : IsTopNilpotent D (x • Y) := hconj.1 hN
  have hx : IsLieExponential D (x • Y) (x * e * x⁻¹) := hconj.2 e heY
  change x • Y = Y ↔ f x ∈ B.centralizer δ
  rw [h.factor, centralizer_translate (hcent x)]
  constructor
  · intro hxy
    rw [hxy] at hx
    have eq := (heD.1 Y hN).1.unique hx heY
    simpa only [f, map_mul, map_inv, heg] using congrArg f eq
  · intro hxe
    apply unique.unique _ ⟨hN, e, heY, heg⟩
    refine ⟨hN', _, hx, ?_⟩
    rw [map_mul, map_mul, map_inv, heg]
    exact hxe

/-- The logarithm of the unipotent factor in the connected fixed group, from the
prime-to-`p` fixed-group theorem and the local exponential bijection. -/
theorem jordanLogarithm : JordanLogarithmStatement.{u, v, w} :=
  jordanLogarithmOfFixed primeToFixed localExponential

end Langlands.Endoscopy.Weighted
