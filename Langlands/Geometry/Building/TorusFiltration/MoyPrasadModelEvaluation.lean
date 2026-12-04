import Langlands.Geometry.Building.TorusFiltration.MoyPrasad

/-! # Evaluating the integer-shift map in a smooth model -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme
open Langlands.GroupScheme.IntegralModel Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.GroupScheme.IntegralModel

/-- Over a principal ideal domain, a vector in a positive Lie-lattice
power is the image of an integral tangent multiplied by a generator of the
corresponding maximal-ideal power. -/
theorem exists_smul_lieMap_of_mem_lieLatticeAt {R K : Type u} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (M : IntegralModel R K G) (n : ℕ+)
    {Y : GenericLie R G} (hY : Y ∈ M.lieLatticeAt n) :
    ∃ (b : (IsLocalRing.maximalIdeal R ^ (n : ℕ) : Ideal R)) (X : M.LieModule),
      (b : R) • M.lieMap X = Y := by
  let I := (IsLocalRing.maximalIdeal R ^ (n : ℕ) : Ideal R)
  let b := Submodule.IsPrincipal.generator I
  change Y ∈ I • M.lieLattice at hY
  rw [← Ideal.span_singleton_generator I, Submodule.ideal_span_singleton_smul] at hY
  obtain ⟨Z, hZ, hZY⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hY
  obtain ⟨X, hX⟩ := (M.mem_lieLattice Z).mp hZ
  exact ⟨⟨b, Submodule.IsPrincipal.generator_mem I⟩, X, (congrArg (b • ·) hX).trans hZY⟩

end Langlands.GroupScheme.IntegralModel

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffine T.X.left] (hT : IsTorus T.toGrp)

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F

private theorem level_le_twice (n : ℕ+) : n ≤ 2 * n := by
  rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.val_ofNat]
  omega

private theorem twice_level_coe (n : ℕ+) : ((2 * n : ℕ+) : ℕ) ≤ 2 * (n : ℕ) := by
  rw [PNat.mul_coe, PNat.val_ofNat]

/-- A computation of the congruence–Lie map in a smooth model mapping into the
chosen fractional-depth model gives the integer-depth torus comparison. -/
theorem minimalCongruentMoyPrasadHom_of_model
    (h𝔩 : CongruenceModelLieLatticeStatement.{u}) (hF : CongruenceLieFunctorialityStatement.{u})
    (r s : ℝ≥0) (hr : 1 ≤ r) (hs : s ≤ r + ⌊r⌋₊)
    (M : IntegralModel O K T.toGrp)
    (hM : M.IsSmooth) (hp : M.integralPoints ≤ minimalCongruentPoints F T hT (torusMoyPrasadBase r))
    (g : minimalCongruentPoints F T hT r) (Y : minimalCongruentLie F T hT r) :
    let n := torusMoyPrasadLevel r hr
    ∀ (x : M.congruenceSubgroupAt n) (X : M.lieLatticeAt n),
      x.val = g.val → X.val = Y.val →
      M.congruenceLieHom hM (level_le_twice n) (twice_level_coe n) x =
        Multiplicative.ofAdd (Submodule.Quotient.mk X) →
      minimalCongruentMoyPrasadHom F T hT h𝔩 r s hr hs g =
        Multiplicative.ofAdd (Submodule.Quotient.mk Y) := by
  intro n x X hx hX heval
  let N := minimalCongruentModel F T hT (torusMoyPrasadBase r)
  have hmap : M.integralPoints.map (rationalPoints.map (𝟙 T.toGrp)) ≤ N.val.integralPoints := by
    rintro _ ⟨w, hw, rfl⟩
    rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id, N.property.2.2]
    exact hp hw
  obtain ⟨φ⟩ := exists_hom_of_map_integralPoints_le IntegralModel.smoothHomExtension F hM rfl hmap
  have hpoint : φ.congruenceSubgroupMap n x = MulEquiv.subgroupCongr
      (congruenceSubgroupAt_torusMoyPrasadLevel F T hT r hr).symm g := by
    apply Subtype.ext
    change x.val ≫ (𝟙 T.toGrp : T.toGrp ⟶ T.toGrp).hom.hom = g.val
    rw [Grp.id_hom_hom, Category.comp_id, hx]
  have hn := DFunLike.congr_fun
    (hF O K T.toGrp T.toGrp M N.val hM N.property.1 (𝟙 _) φ n (2 * n)
      (level_le_twice n) (twice_level_coe n)) x
  change N.val.congruenceLieHom N.property.1 (level_le_twice n) (twice_level_coe n)
      (φ.congruenceSubgroupMap n x) =
    Multiplicative.ofAdd (φ.congruenceLieQuotientMap n (2 * n)
      (Multiplicative.toAdd (M.congruenceLieHom hM (level_le_twice n) (twice_level_coe n) x))) at hn
  rw [heval] at hn
  rw [minimalCongruentMoyPrasadHom_apply, ← hpoint, hn]
  apply congrArg Multiplicative.ofAdd
  change minimalCongruentMoyPrasadLieMap F T hT h𝔩 r s hr hs
      (φ.congruenceLieQuotientMap n (2 * n) (Submodule.Quotient.mk X)) =
    Submodule.Quotient.mk Y
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change GenericLie.map O (𝟙 T.toGrp) X.val = Y.val
  exact (GenericLie.map_id O X.val).trans hX

end Langlands.Geometry.Building
