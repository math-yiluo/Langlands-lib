import Langlands.Endoscopy.Weighted.LeviDescentActual
import Langlands.Endoscopy.Weighted.LeviDescentProof
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof
import Langlands.Endoscopy.Weighted.LeviIwasawa
import Langlands.Endoscopy.Weighted.UnipotentPushforward
import Langlands.Endoscopy.Weighted.UnipotentHaar
import Langlands.Endoscopy.Weighted.LeviBracket
import Langlands.Endoscopy.Weighted.LeviKillingPairing
import Langlands.Endoscopy.Weighted.LeviLattice
import Langlands.Endoscopy.Weighted.LeviLatticeActual
import Langlands.Endoscopy.Weighted.LeviIwasawaProof
import Langlands.Endoscopy.Weighted.UnipotentPushforwardProof
import Langlands.Endoscopy.Weighted.UnipotentHaarProof
import Langlands.Endoscopy.Weighted.LeviBracketProof
import Langlands.Endoscopy.Weighted.LeviKillingPairingProof
import Langlands.Endoscopy.Weighted.LeviLatticeProof
import Langlands.Endoscopy.Weighted.LeviLatticeActualProof
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # Proof of the actual Levi descent of the weighted Lie integral -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open MulAction ActionOrbital
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u i j k l

local instance actualDescentPointTop {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : TopologicalSpace (GroupScheme.rationalPoints H) :=
  rationalPointTopology F H.X

local instance actualDescentPointMeasurable {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] :
    MeasurableSpace (GroupScheme.rationalPoints H) := borel _

local instance actualDescentPointBorel {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : BorelSpace (GroupScheme.rationalPoints H) := ⟨rfl⟩

local instance actualDescentLieTop {F : Type u} [Field F] [TopologicalSpace F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    TopologicalSpace (RationalLie.Space H) := moduleTopology F _

local instance actualDescentLieMeasurable {F : Type u} [Field F] [TopologicalSpace F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    MeasurableSpace (RationalLie.Space H) := borel _

local instance actualDescentLieBorel {F : Type u} [Field F] [TopologicalSpace F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    BorelSpace (RationalLie.Space H) := ⟨rfl⟩

local instance actualDescentLieContinuousAdd {F : Type u} [Field F] [TopologicalSpace F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    ContinuousAdd (RationalLie.Space H) := ModuleTopology.continuousAdd F _

namespace LeviDescentActual

/-- The differential of a homomorphism intertwines the adjoint actions of rational points. -/
theorem smul_targetMapLieHom {F : Type u} [Field F]
    {H G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (f : H ⟶ G) (m : GroupScheme.rationalPoints H) (y : RationalLie.Space H) :
    GroupScheme.rationalPoints.map f m • GroupScheme.Lie.targetMapLieHom f F y =
      GroupScheme.Lie.targetMapLieHom f F (m • y) := by
  change GroupScheme.adjoint G F (GroupScheme.AffineWeil.sectionsCoeffEquiv F G
      (GroupScheme.rationalPoints.map f m)) (GroupScheme.Lie.targetMapLinear f F y) =
    GroupScheme.Lie.targetMapLinear f F
      (GroupScheme.adjoint H F (GroupScheme.AffineWeil.sectionsCoeffEquiv F H m) y)
  rw [GroupScheme.lieKernelHomLinear_adjoint, GroupScheme.AffineWeil.sectionsCoeffEquiv_target]

/-- The dynamic unipotent subgroup scheme of a cocharacter of an affine group is affine. -/
theorem unipotentScheme_isAffineHom {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme ν).X.hom := by
  have : IsClosedImmersion (GroupScheme.Dynamic.Affine.unipotentHom ν).hom.hom.left :=
    GroupScheme.Dynamic.Affine.isClosedSubgroup_unipotentHom ν
  rw [← (GroupScheme.Dynamic.Affine.unipotentHom ν).hom.hom.w]
  infer_instance

/-- The coset `H f(m) g` of `leviCoset` through a representative of the Levi coset. -/
theorem leviCoset_out {G : Type*} [Group G] {M : Type*} [Group M] (f : M →* G)
    (H : Subgroup G) (HM : Subgroup M) (hf : HM.map f ≤ H) (g : G) (p : LeftQuotient HM) :
    leviCoset f H HM hf g p = Quotient.mk _ (f p.out * g) := by
  conv_lhs => rw [← Quotient.out_eq p]
  rfl

/-- A rational point acts on the Lie algebra by Lie algebra automorphisms. -/
theorem smul_lie_rational {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (g : GroupScheme.rationalPoints G)
    (a b : RationalLie.Space G) : g • ⁅a, b⁆ = ⁅g • a, g • b⁆ :=
  (RationalLie.conjugation G g).map_lie a b

/-- A rational point fixes `0` in the Lie algebra. -/
theorem smul_zero_rational {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (g : GroupScheme.rationalPoints G) :
    g • (0 : RationalLie.Space G) = 0 :=
  map_zero (RationalLie.conjugation G g)

/-- The discriminant is invariant under the action of rational points. -/
theorem lieDiscriminant_smul_rational {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (g : GroupScheme.rationalPoints G) (y : RationalLie.Space G) :
    lieDiscriminant F (g • y) = lieDiscriminant F y :=
  leviDiscriminant.{u, u, u}.1 (RationalLie.conjugation G g) y

/-- `d⁻¹ = s / t` when `t = s d` with `s ≠ 0`, after `ENNReal.ofReal`. -/
theorem ofReal_inv_eq_ratio {d s t : ℝ} (hs : s ≠ 0) (ht : t = s * d) :
    ENNReal.ofReal d⁻¹ = ENNReal.ofReal (s / t) := by
  rw [ht, div_mul_cancel_left₀ hs]

end LeviDescentActual

set_option maxHeartbeats 800000 in
open LeviDescentActual in
/-- The actual Levi descent, from the seven structural inputs. -/
theorem leviDescentActual_of
    (hIw : LeviIwasawaStatement.{u})
    (hPush : UnipotentPushforwardStatement.{u})
    (hHaar : UnipotentHaarStatement.{u})
    (hBr : LeviBracketStatement.{u})
    (hKill : LeviKillingPairingStatement.{u})
    (hLat : LeviLatticeStatement.{u, u, u})
    (hLatA : LeviLatticeActualStatement.{u}) :
    LeviDescentActualStatement.{u, i, j, k, l} := by
  intro F _ _ _ _ _ G _ _ _ hG M hspecial χ _ _ _ x hD hcent hclosed hstab dg _ dl _ hdg hdl
    dh _ _ dhL _ _ hdh _ _ _ _ ν νL hν hνL I _ V _ _ _ _ _ dv _ IL _ VL _ _ _ _ _ dvL _ Y YL hY
    hwY hwYL hf hfL
  -- the instances of the unipotent radicals
  have hU : IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme
      (M.genericCocharacter χ)).X.hom := unipotentScheme_isAffineHom _
  have hUbar : IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme
      (M.genericCocharacter (GroupScheme.Dynamic.oppositeCocharacter χ))).X.hom :=
    unipotentScheme_isAffineHom _
  have hUbar' : IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme
      (GroupScheme.Dynamic.oppositeCocharacter (M.genericCocharacter χ))).X.hom :=
    unipotentScheme_isAffineHom _
  have hZ : IsAffineHom (GroupScheme.Dynamic.Affine.centralizerScheme
      (M.genericCocharacter χ)).X.hom := ‹IsAffineHom (M.cellLevi χ).X.hom›
  -- the equivariance of the differential
  have he : ∀ (m : GroupScheme.rationalPoints (M.cellLevi χ)) (y : RationalLie.Space (M.cellLevi χ)),
      GroupScheme.rationalPoints.map (M.cellLeviHom χ) m •
          GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F y =
        GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F (m • y) :=
    smul_targetMapLieHom _
  -- the Haar measures on the unipotent radical and its Lie algebra, and the lattice
  obtain ⟨hlatC, hlatO, ⟨du, hduH, hdu⟩, ⟨dn, hdnH, hdn⟩⟩ := hHaar hG M hspecial χ
  have hKmeas : MeasurableSet (M.integralPoints : Set (GroupScheme.rationalPoints G)) :=
    M.isOpen_integralPoints_localField.measurableSet
  have hdk : IsProbabilityMeasure
      (dg.comap (Subtype.val : M.integralPoints → GroupScheme.rationalPoints G)) := by
    have hemb : MeasurableEmbedding
        (Subtype.val : M.integralPoints → GroupScheme.rationalPoints G) :=
      MeasurableEmbedding.subtype_coe hKmeas
    constructor
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe]
    exact hdg
  -- the decomposition `𝔤 = 𝔩 ⊕ 𝔲 ⊕ 𝔲̄` and the splitting of the lattice
  obtain ⟨hinj, hcompl, hdisj, hdec⟩ := hLatA hG M hspecial χ
  have hsplit : ∀ (z : RationalLie.Space (M.cellLevi χ)) (N : RationalLie.Space G),
      N ∈ unipotentLie M χ →
      (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F z + N ∈ RationalLie.lattice M ↔
        GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F z ∈ RationalLie.lattice M ∧
          N ∈ RationalLie.lattice M) := by
    intro z N hN
    let latA : AddSubgroup (RationalLie.Space G) :=
      { carrier := RationalLie.lattice M
        add_mem' := fun {a b} ha hb => by
          simp only [RationalLie.lattice, Set.mem_ofPred_eq, map_add] at ha hb ⊢
          exact add_mem ha hb
        zero_mem' := by
          simp only [RationalLie.lattice, Set.mem_ofPred_eq, map_zero]
          exact zero_mem _
        neg_mem' := fun {a} ha => by
          simp only [RationalLie.lattice, Set.mem_ofPred_eq, map_neg] at ha ⊢
          exact neg_mem ha }
    exact hLat (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F).toLinearMap
      (unipotentLie M χ) _ latA hcompl.disjoint hdisj hdec z N hN
  -- the change of variables on the unipotent radical at each Levi conjugate of `x`
  have hC : ∀ (m : GroupScheme.rationalPoints (M.cellLevi χ))
      (φ : RationalLie.Space G → ℝ≥0∞), Measurable φ →
      ∫⁻ t, φ ((t : GroupScheme.rationalPoints G)⁻¹ •
          GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F (m⁻¹ • x) -
          GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F (m⁻¹ • x)) ∂du =
        ENNReal.ofReal (lieDiscriminantFactor F x /
          lieDiscriminantFactor F (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x)) *
          ∫⁻ N, φ N ∂dn := by
    intro m φ hφ
    have hμ := M.genericCocharacter_opposite χ
    obtain ⟨hu, hubar⟩ := hBr hG (M.genericCocharacter χ)
      (M.genericCocharacter (GroupScheme.Dynamic.oppositeCocharacter χ)) hμ (m⁻¹ • x)
    obtain ⟨hpair, hpair'⟩ := hKill hG (M.genericCocharacter χ)
      (M.genericCocharacter (GroupScheme.Dynamic.oppositeCocharacter χ)) hμ
    have hu' : ∀ N ∈ unipotentLie M χ, LieAlgebra.ad F (RationalLie.Space G)
        (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F (m⁻¹ • x)) N ∈
          unipotentLie M χ := hu
    have hez : GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F (m⁻¹ • x) =
        GroupScheme.rationalPoints.map (M.cellLeviHom χ) m⁻¹ •
          GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x := (he _ _).symm
    have hker : ∀ y : RationalLie.Space G,
        ⁅GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F (m⁻¹ • x), y⁆ = 0 →
        y ∈ LinearMap.range (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F :
          RationalLie.Space (M.cellLevi χ) →ₗ[F] RationalLie.Space G) := by
      intro y hy
      rw [hez, map_inv] at hy
      have h1 : ⁅GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x,
          GroupScheme.rationalPoints.map (M.cellLeviHom χ) m • y⁆ = 0 := by
        have h2 := congrArg (fun v => GroupScheme.rationalPoints.map (M.cellLeviHom χ) m • v) hy
        simp only [smul_lie_rational, smul_zero_rational, smul_inv_smul] at h2
        exact h2
      obtain ⟨w, hw⟩ := hcent _ h1
      refine ⟨m⁻¹ • w, ?_⟩
      change GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F (m⁻¹ • w) = y
      change GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F w = _ at hw
      rw [← he, hw, map_inv, inv_smul_smul]
    have hLD := leviDiscriminant.{u, u, u}.2
      (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F) (unipotentLie M χ) _ hinj hcompl
      hdisj (m⁻¹ • x) (killingForm F (RationalLie.Space G)) hker
      (fun a b => LieModule.traceForm_apply_lie_apply' F _ _ _ a b) hpair hpair' hu' hubar
    have hDz : lieDiscriminant F
        (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F (m⁻¹ • x)) ≠ 0 := by
      rw [hez, lieDiscriminant_smul_rational]
      exact hD
    have hdet : LinearMap.det ((LieAlgebra.ad F (RationalLie.Space G)
        (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F (m⁻¹ • x))).restrict hu') ≠ 0 := by
      intro h0
      apply hDz
      rw [hLD.1, h0]
      ring
    have hDx : lieDiscriminant F (m⁻¹ • x) ≠ 0 := by
      intro h0
      apply hDz
      rw [hLD.1, h0]
      ring
    have hfpos : 0 < lieDiscriminantFactor F (m⁻¹ • x) :=
      Real.sqrt_pos.mpr (AbsoluteValue.pos _ hDx)
    have hfx : lieDiscriminantFactor F x = lieDiscriminantFactor F (m⁻¹ • x) := by
      unfold lieDiscriminantFactor
      rw [lieDiscriminant_smul_rational]
    have hfex : lieDiscriminantFactor F (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x) =
        lieDiscriminantFactor F
          (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F (m⁻¹ • x)) := by
      unfold lieDiscriminantFactor
      rw [hez, lieDiscriminant_smul_rational]
    have hratio := (congr_arg₂ (fun a b => ENNReal.ofReal (a / b)) hfx hfex).trans
      (ofReal_inv_eq_ratio hfpos.ne' hLD.2).symm
    exact (@hPush F _ _ _ _ G _ _ hG M hspecial χ _ _ du _ hdu dn hdnH hdn (m⁻¹ • x) hu' hdet
      φ hφ).trans
      (congrArg (· * ∫⁻ N, φ N ∂dn) hratio.symm)
  refine leviDescent.{u, u, u, u, u, i, j, k, l}
    (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F)
    (GroupScheme.rationalPoints.map (M.cellLeviHom χ)) he x hD ν νL
    (GroupScheme.IntegralModel.subgroupFunctorPoints
      (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ))) M.integralPoints du
    (dg.comap Subtype.val) ?_ (unipotentLie M χ) dn (RationalLie.lattice M) hlatO.measurableSet
    (fun c hc y => RationalLie.smul_mem_lattice M hc y) hsplit hdn hC dv dvL Y YL hY hwY hwYL
    hf hfL
  intro Φ hΦ
  rw [hIw hG M hspecial χ dg dl du hdg hdl hdu _ _ hstab.le hclosed hstab.ge dh dhL hdh ν νL hν
    hνL Φ hΦ]
  simp_rw [leviCoset_out]

/-- The actual Levi descent of the weighted Lie integral of the unit test of the integral
Lie lattice (Waldspurger 2009, §4.4, p. 146 after display (4) to p. 147). -/
theorem leviDescentActual : LeviDescentActualStatement.{u, i, j, k, l} :=
  leviDescentActual_of LeviIwasawaProof.leviIwasawa
    UnipotentPushforward.unipotentPushforward unipotentHaar leviBracket leviKillingPairing
    leviLattice.{u, u, u} leviLatticeActual

end Langlands.Endoscopy.Weighted
