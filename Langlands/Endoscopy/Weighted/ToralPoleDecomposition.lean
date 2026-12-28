import Langlands.Endoscopy.Weighted.RootShell
import Langlands.Endoscopy.Weighted.SplitToralTransport
import Langlands.GroupScheme.IntegralModel.DynamicLimitIntegrality

/-! # A simple pole in a split toral Iwasawa decomposition -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction Plancherel
open LeviDescentActual LeviLatticeActual LeviIwasawaProof LocalField
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ G}
    {M : IntegralModel ↥𝒪[F] F G}
    {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
    {z : Space G}
local notation "U" => IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ))
local notation "H" => MonoidHom.range (rationalPoints.map j)

/-- The direction centralizes exactly the torus, and the positive root
coordinate has integral displacement through the first fractional ideal. -/
structure ToralPoleLine (M : IntegralModel ↥𝒪[F] F G)
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group) (j : T.toGrp ⟶ G)
    (z : Space G) (x : F → rationalPoints G) : Prop where
  direction : Dynamic.centralizer (M.genericCocharacter χ) = SubgroupFunctor.range j
  radical : ∀ s, x s ∈ IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ))
  sub : ∀ s t, (x s)⁻¹ * x t = x (t - s)
  pole : ∀ s : Fˣ, (fieldOrderUnits F s).toAdd = -1 → x s ∉ M.integralPoints
  displacement : ∃ X ∈ lattice M, ∀ s, (x s)⁻¹ • z = z + (s * uniformizer F) • X

namespace ToralPoleLine
variable {x : F → rationalPoints G} (P : ToralPoleLine M χ j z x)
include P

theorem support (hz : z ∈ lattice M) (i : ResidueField F) :
    (x (poleLift i))⁻¹ • z ∈ lattice M := by
  obtain ⟨X, hX, he⟩ := P.displacement
  rw [he, poleLift, div_mul_cancel₀ _ (uniformizer_ne_zero F)]
  exact M.lieLattice.add_mem (x := (GenericLie.equiv ↥𝒪[F] G).symm z) hz
    (M.lieLattice.smul_mem (residueLift i)
      (show (GenericLie.equiv ↥𝒪[F] G).symm X ∈ M.lieLattice from hX))

theorem separate (i k : ResidueField F)
    (h : (x (poleLift i))⁻¹ * x (poleLift k) ∈ M.integralPoints) : i = k := by
  by_contra hne
  obtain ⟨s, hs, hv⟩ := poleLift_sub (Ne.symm hne)
  rw [P.sub, ← hs] at h
  exact P.pole s hv h

/-- The torus coordinate modulo integral points is unique. -/
theorem projection {a b : rationalPoints G} (ha : a ∈ H) (hb : b ∈ H) (s t : F)
    (he : (a * x s)⁻¹ * (b * x t) ∈ M.integralPoints) : a⁻¹ * b ∈ M.integralPoints := by
  have h : a⁻¹ * b ∈ (Dynamic.centralizer (M.genericCocharacter χ)).carrier (Over.mk (𝟙 _)) := by
    rw [P.direction]
    exact SubgroupFunctor.mem_range.mpr ((H).mul_mem ((H).inv_mem ha) hb)
  have hu : (a⁻¹ * b) * x t * (a⁻¹ * b)⁻¹ ∈ U :=
    Dynamic.conj_mem_unipotent _ (Dynamic.centralizer_le_parabolic _ _ h) (P.radical t)
  apply M.mem_integralPoints_of_unipotent_mul χ ((U).mul_mem ((U).inv_mem (P.radical s)) hu) h
  rw [show (x s)⁻¹ * (a⁻¹ * b * x t * (a⁻¹ * b)⁻¹) * (a⁻¹ * b) =
    (a * x s)⁻¹ * (b * x t) by group]
  exact he

attribute [local instance] affine_cell
variable [LocallyOfFiniteType G.X.hom]

/-- The entire integral support is represented by the torus times the
residue field family of simple poles. -/
theorem mem_iff [IsAffine G.X.left] (hm : IsReductive M.group)
    (h : SplitToralTarget j z) (hz : z ∈ lattice M)
    (ho : FML.ord F (lieDiscriminant F z) = 2) (g : rationalPoints G) :
    g⁻¹ • z ∈ lattice M ↔ ∃ a ∈ H, ∃ i : ResidueField F,
      (a * x (poleLift i))⁻¹ * g ∈ M.integralPoints := by
  have hc : Dynamic.centralizer (M.genericCocharacter χ) = Lie.elementCentralizer G z.toMul :=
    P.direction.trans h.centralizer.2
  have hfix (a : rationalPoints G) (ha : a ∈ H) : a⁻¹ • z = z := by
    rw [← mem_stabilizer_iff, stabilizer_eq_elementCentralizer, ← h.centralizer.2]
    exact SubgroupFunctor.mem_range.mpr ((H).inv_mem ha)
  constructor
  · intro hg
    have hv : z ∈ LinearMap.range (Lie.targetMapLinear (M.cellLeviHom χ) F) := by
      rw [← SubgroupFunctor.lie_eq_range _ _ _ (M.isRepresentedBy_cellLeviHom χ), hc]
      exact Lie.mem_elementCentralizerLie_self z.toMul
    obtain ⟨y, hy⟩ := hv
    have he : leviLie M χ y = z := hy
    have A : ToralCell M χ y := ⟨M.isConnectedReductive_generic_of_isReductive hm,
      M.isConnectedReductive_special_of_isReductive hm, by rw [he]; exact ⟨T, j, h.maximal, h.centralizer⟩⟩
    have hd : lieDiscriminant F y = 1 := by
      change detModuloKernel (LieAlgebra.ad F _ y) = 1
      rw [ToralCell.ad_eq_zero (M := M) (χ := χ) (by rwa [he]),
        Unramified.RadicalNormalization.detModuloKernel_zero]
    have hr : lieDiscriminantFactor F y / lieDiscriminantFactor F z = residueCardinality F := by
      rw [lieDiscriminantFactor, lieDiscriminantFactor, hd, map_one, Real.sqrt_one,
        residueNormalizedAbsoluteValue_of_ord_eq F (n := 2) (by simpa using ho),
        zpow_neg, zpow_ofNat, Real.sqrt_inv, Real.sqrt_sq (by positivity), one_div, inv_inv]
    obtain ⟨l, t, ht, k, hk, rfl⟩ := levi_unipotent_integral_factor M χ A.group A.special g
    rw [mul_inv_rev, mul_smul, smul_mem_lattice M (M.integralPoints.inv_mem hk)] at hg
    have ha : rationalPoints.map (M.cellLeviHom χ) l ∈ H := by
      have hl := cellLeviHom_mem_centralizer M χ l
      rw [P.direction] at hl
      exact SubgroupFunctor.mem_range.mp hl
    obtain ⟨_, hcover⟩ := A.radical_cosets_at (I := ResidueField F) he hr.le
      ⟨l, rfl⟩ ht hg
    obtain ⟨i, hi⟩ := hcover (fun i => x (poleLift i)) (fun _ => P.radical _)
      (fun i => by rw [hfix _ ha]; exact P.support hz i) P.separate
    refine ⟨_, ha, i, ?_⟩
    rw [mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel_left, ← mul_assoc]
    exact M.integralPoints.mul_mem hi hk
  · rintro ⟨a, ha, i, hk⟩
    have hs := P.support hz i
    let k := (a * x (poleLift i))⁻¹ * g
    have e : g = a * x (poleLift i) * k := (mul_inv_cancel_left _ _).symm
    rw [e, mul_inv_rev, mul_smul, smul_mem_lattice M (M.integralPoints.inv_mem hk),
      mul_inv_rev, mul_smul, hfix _ ha]
    exact hs

end ToralPoleLine
end Langlands.Endoscopy.Weighted.RationalLie
