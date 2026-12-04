import Langlands.Geometry.Building.KPMoyPrasadCongruenceRootAgreement
import Langlands.Geometry.Building.KPMoyPrasadCongruenceTorusAgreement
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadFunctorialityProof

/-! # Agreement with the integer-shift comparison on the depth group -/

noncomputable section


universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- A congruence–Lie value with a given representative is unchanged when the level and the
second level are replaced by equal ones and the point and the representative by the same
elements at the new level. -/
theorem congruenceLieHom_eq_mk_of_level_eq
    {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    {N : IntegralModel R K G} (hN : N.IsSmooth) {n n' m m' : ℕ+}
    (hn : n = n') (hm : m = m') (hnm : n ≤ m) (hmn : (m : ℕ) ≤ 2 * (n : ℕ))
    (hnm' : n' ≤ m') (hmn' : (m' : ℕ) ≤ 2 * (n' : ℕ))
    (z : N.congruenceSubgroupAt n) (z' : N.congruenceSubgroupAt n') (hz : z.val = z'.val)
    (Z : N.lieLatticeAt n) (Z' : N.lieLatticeAt n') (hZ : Z.val = Z'.val)
    (h : N.congruenceLieHom hN hnm hmn z = Multiplicative.ofAdd (Submodule.Quotient.mk Z)) :
    N.congruenceLieHom hN hnm' hmn' z' = Multiplicative.ofAdd (Submodule.Quotient.mk Z') := by
  subst hn hm
  obtain rfl : z = z' := Subtype.ext hz
  obtain rfl : Z = Z' := Subtype.ext hZ
  exact h

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  {B : BuildingData F H} {hT : IsTorus B.centralizer.Z} {x : B.Apartment}
  {r s : ℝ≥0}

local notation "O" => fixedFieldIntegers F
local notation "T" => B.centralizerTorus hT
local notation "Zr" => minimalCongruentLie F T hT r
local notation "Jr" => B.minimalCongruentMoyPrasad hT x r
local notation "Vr" => B.moyPrasadDepthLie hT x r

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
/-- The two comparisons agree on the torus image when the weakly induced
comparison agrees with the integer-shift torus homomorphism. -/
theorem IsMoyPrasadProductHom.eq_congruence_on_torus
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (D : B.MoyPrasadCongruenceData hT x r s)
    (hr₁ : 1 ≤ r) (hs₁ : s ≤ r + ⌊r⌋₊)
    (he : moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak =
      minimalCongruentMoyPrasadHom F T hT congruenceModelLieLattice r s hr₁ hs₁)
    (g : Jr) (hg : g.val ∈ (B.minimalCongruentTorusFiltration hT r).map
      (rationalPoints.map B.centralizer.j)) :
    φ g = D.hom g := by
  have hfloor : ⌊r⌋₊ = (D.n : ℕ) := by
    have h := congrArg (fun t : ℝ≥0 => ⌊t⌋₊) D.depth_eq
    rw [h, Nat.floor_add_natCast bot_le, Nat.floor_eq_zero.mpr D.r₀_lt_one, zero_add]
  have hn : torusMoyPrasadLevel r hr₁ = D.n := Subtype.ext hfloor
  have hbase : torusMoyPrasadBase r = D.r₀ := by
    unfold torusMoyPrasadBase
    have h := congrArg (fun t : ℝ≥0 => t - ((D.n : ℕ) : ℝ≥0)) D.depth_eq
    simp only [add_tsub_cancel_right] at h
    rw [hfloor]
    exact h
  let M := minimalCongruentModel F T hT (torusMoyPrasadBase r)
  have hM : M.val.IsSmooth := M.property.1
  have hp : (M.val.integralPoints.map (rationalPoints.map B.centralizer.j)) ≤
      D.source.model.integralPoints := by
    rw [D.source.points_eq, M.property.2.2, hbase]
    exact B.torusImage_le_minimalCongruentMoyPrasad hT x D.r₀
  obtain ⟨f⟩ := fixedField_hasSmoothHomExtension smoothHomExtension F (T).toGrp H B.centralizer.j
    M.val D.source.model hM (fun z hz => hp (Subgroup.mem_map_of_mem _ hz))
  obtain ⟨u, hu, hug⟩ := Subgroup.mem_map.mp hg
  let u' : minimalCongruentPoints F T hT r := ⟨u, hu⟩
  let a := (MulEquiv.subgroupCongr
    (congruenceSubgroupAt_torusMoyPrasadLevel F T hT r hr₁).symm) u'
  let n := torusMoyPrasadLevel r hr₁
  have hnn : n ≤ 2 * n := by
    rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.val_ofNat]
    omega
  have hmm : ((2 * n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by rw [PNat.mul_coe, PNat.val_ofNat]
  obtain ⟨Z, hZ⟩ := Submodule.Quotient.mk_surjective _
    (Multiplicative.toAdd (M.val.congruenceLieHom hM hnn hmm a))
  have hZ₀ : M.val.congruenceLieHom hM hnn hmm a =
      Multiplicative.ofAdd (Submodule.Quotient.mk Z) :=
    Multiplicative.toAdd.injective hZ.symm
  have hZr : Z.val ∈ Zr :=
    (lieLatticeAt_torusMoyPrasadLevel F T hT congruenceModelLieLattice r hr₁).le Z.2
  let X : (Zr).toAddSubgroup := ⟨Z.val, hZr⟩
  let Y : (Vr).toAddSubgroup :=
    ⟨GenericLie.map O B.centralizer.j X.val,
      B.minimalCongruentTorusLie_le_moyPrasadDepthLie hT x r
        (Submodule.mem_map_of_mem X.2)⟩
  have hX :
      moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak u' =
        Multiplicative.ofAdd (QuotientAddGroup.mk X) :=
    moyPrasadWeaklyInducedTorusHom_eq_mk F hT hr hrs hs hWeak hr₁ hs₁ he u' Z hnn hmm hZ₀ hZr
  refine (hφ.1 u' g hug.symm X Y rfl hX).trans ?_
  symm
  have hdouble (k : ℕ+) : 2 * k = k + k :=
    PNat.eq (by rw [PNat.mul_coe, PNat.val_ofNat, PNat.add_coe, two_mul])
  let a' : M.val.congruenceSubgroupAt D.n := ⟨a.val, by rw [← hn]; exact a.2⟩
  let Z' : M.val.lieLatticeAt D.n := ⟨Z.val, by rw [← hn]; exact Z.2⟩
  have hnn' : D.n ≤ D.n + D.n := by
    rw [← PNat.coe_le_coe, PNat.add_coe]; exact Nat.le_add_right _ _
  have hmm' : ((D.n + D.n : ℕ+) : ℕ) ≤ 2 * (D.n : ℕ) := by rw [PNat.add_coe, two_mul]
  have hZ' := congruenceLieHom_eq_mk_of_level_eq (N := M.val) (n := n) (n' := D.n)
    (m := 2 * n) (m' := D.n + D.n) hM hn
    ((hdouble n).trans (congrArg (fun k : ℕ+ => k + k) hn)) hnn hmm hnn' hmm' a a' rfl Z Z' rfl hZ₀
  exact D.hom_eq_mk_of_modelHom hM f g a' hug.symm Z' Y rfl hZ'

/-- Agreement on the torus and on the root factors gives agreement on the depth group. -/
theorem IsMoyPrasadProductHom.eq_congruence
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (D : B.MoyPrasadCongruenceData hT x r s)
    (hr₁ : 1 ≤ r) (hs₁ : s ≤ r + ⌊r⌋₊)
    (he : moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak =
      minimalCongruentMoyPrasadHom F T hT congruenceModelLieLattice r s hr₁ hs₁) :
    φ = D.hom :=
  B.minimalCongruentMoyPrasad_hom_ext hT
    (hφ.eq_congruence_on_torus D hr₁ hs₁ he)
    (hφ.eq_congruence_on_rootBlock D)

end MaximalUnramified.BuildingData
end Langlands.Geometry.Building
