import Langlands.Covering.KazhdanPatterson.KPComparisonJacquetPolynomialObstruction
import Langlands.Covering.KazhdanPatterson.KPProfileMaximalStrictSpectra
import Langlands.Covering.KazhdanPatterson.KPUniformRankOneSocle
import Langlands.Covering.KazhdanPatterson.CoverIwahoriTransport
import Langlands.Covering.KazhdanPatterson.CoverOppositeJacquetReversal

/-! # The opposite Jacquet obstruction for representations with comparison-shuffle profiles -/

noncomputable section

open _root_.Polynomial

namespace Langlands.ModuleEnd

universe uV uW

variable {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A linear map intertwining two endomorphisms intertwines their polynomial expressions. -/
theorem aeval_apply_of_intertwine (f : V →ₗ[ℂ] W) (S : Module.End ℂ V) (T : Module.End ℂ W)
    (h : ∀ v, f (S v) = T (f v)) (p : ℂ[X]) (v : V) :
    f (aeval S p v) = aeval T p (f v) := by
  have hpow : ∀ (j : ℕ) (v : V), f ((S ^ j) v) = (T ^ j) (f v) := by
    intro j
    induction j with
    | zero => intro v; rfl
    | succ j ih =>
      intro v
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial j a =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, hpow]

/-- If an injective linear map intertwines `S` with `T`, every polynomial annihilating `T`
annihilates `S`. -/
theorem aeval_eq_zero_of_injective_intertwine (f : V →ₗ[ℂ] W) (hf : Function.Injective f)
    (S : Module.End ℂ V) (T : Module.End ℂ W) (h : ∀ v, f (S v) = T (f v)) (p : ℂ[X])
    (hT : aeval T p = 0) : aeval S p = 0 := by
  refine LinearMap.ext fun v => hf ?_
  rw [aeval_apply_of_intertwine f S T h p v, hT, LinearMap.zero_apply, LinearMap.zero_apply,
    map_zero]

end Langlands.ModuleEnd

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape scalar)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General
open OppositeCuspidalJacquetFiltration (leviReverseEquiv)

attribute [local instance] trivialCoefficientAction Langlands.Group.Center.centerCommGroup

universe u v

/-- Reversing the labels moves a single entry in the last position to the first position. -/
private theorem mulSingle_last_rev {m : ℕ} {G : Type*} [One G] (x : G) (i : Fin (m + 1)) :
    (Pi.mulSingle (Fin.last m) x : Fin (m + 1) → G) i.rev =
      (Pi.mulSingle 0 x : Fin (m + 1) → G) i := by
  by_cases hi : i = 0
  · subst hi
    rw [Fin.rev_zero, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · have hrev : i.rev ≠ Fin.last m := fun h => hi (by rw [← Fin.rev_rev i, h, Fin.rev_last])
    rw [Pi.mulSingle_eq_of_ne hrev, Pi.mulSingle_eq_of_ne hi]

/-- The underlying map of an isomorphism of smooth representations is injective. -/
private theorem kpHom_injective_of_iso {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{0, u, u} ℂ G} (e : X ≅ Y) : Function.Injective (SmoothRep.hom e.hom) := by
  intro x y hxy
  have hx : SmoothRep.hom (e.hom ≫ e.inv) x = SmoothRep.hom e.inv (SmoothRep.hom e.hom x) := rfl
  have hy : SmoothRep.hom (e.hom ≫ e.inv) y = SmoothRep.hom e.inv (SmoothRep.hom e.hom y) := rfl
  rw [e.hom_inv_id] at hx hy
  exact hx.trans ((congrArg (SmoothRep.hom e.inv) hxy).trans hy.symm)

section Iwahori

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N n : ℕ}

/-- `kpHasOppositeIwahoriContractionBasis` in any positive rank. -/
theorem kpHasOppositeIwahoriContractionBasis_of_pos (hN : 0 < N)
    (σ : CentralTwoCocycle (GeneralLinear N F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape N)
    (z : Subgroup.center (leviPreimage B σ)) (a : Fin B.length → Fˣ)
    (ha : StrictMono (fun i => ValuativeRel.valuation F (a i : F)))
    (hz : projection σ z.val.val = B.blockScalar F a) :
    letI := D.topology
    Jacquet.HasOppositeIwahoriContractionBasis
      (kpParabolicTriple σ D hn B).U (leviPreimage B σ)
      (kpOppositeParabolicTriple σ D hn B).U z.val.val := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  exact kpHasOppositeIwahoriContractionBasis σ D hn B z a ha hz

end Iwahori

section Polynomials

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : GeneralLinear.BlockShape r)

/-- **The opposite Jacquet obstruction with annihilating polynomials.** The statement of
`kp_not_isUnitarizable_of_comparisonJacquetPolynomials`, with the same independent carrier
universe `v` for `π`, in which the comparison parameters `k, a, b` and the two comparison
conditions on the roots are replaced by the inequality `‖c‖⁻¹ < ‖c'‖` for all roots `c` of `p`
and `c'` of `p'`. -/
theorem kp_not_isUnitarizable_of_jacquetPolynomials
    (w : σ.Extension) (hw : projection σ w = B.reverseMatrix F)
    (g : σ.Extension) (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    let U := kpParabolicTriple σ D hn B
    let O := kpOppositeParabolicTriple σ D hn B
    let X := ((kpNormalizedJacquet σ D hn ε B).obj π).obj
    let Y := ((kpNormalizedJacquet σ D hn ε B.reverse).obj π).obj
    (∀ m ∈ U.M, m * g = g * m) →
    Jacquet.HasOppositeIwahoriContractionBasis U.U U.M O.U g →
    π.obj.IsAdmissible → Nontrivial X →
    ∀ (z : leviPreimage B σ) (p p' : ℂ[X]), p ≠ 0 →
      aeval (X.representation z) p = 0 →
      aeval (Y.representation (kpReverseLeviEquiv σ B w hw D z)) p' = 0 →
      (∀ c c', p.IsRoot c → p'.IsRoot c' → ‖c‖⁻¹ < ‖c'‖) →
      ¬ IsUnitarizable π.obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro U O X Y hcentral hBasis hAdm hX z p p' hp0 hp hp' hroots
  let e := SmoothRep.equivOfIso (kpOppositeNormalizedJacquetReversalIso σ B w hw D hn ε π).symm
  let m' := kpReverseLeviEquiv σ B w hw D z
  have : Nontrivial ((normalizedJacquetFunctor U.U U.M U.closed_U U.normalizes).obj π.obj) := hX
  have hr (m : U.M) : U.modulus m * O.modulus m = 1 :=
    kpParabolicModulus_mul_opposite σ D hn B m
  apply not_isUnitarizable_of_oppositeJacquet_polynomial_norms U.U U.M O.U
    U.closed_U O.closed_U U.normalizes O.normalizes g hcentral hBasis hr π.obj hAdm z Y m'
    e.toLinearEquiv (fun y => e.toIntertwiningMap.isIntertwining _ _ z y) p p' hp0 hp hp'
  intro c c' hc hc'
  exact hroots c c' hc hc'

end Polynomials

section Obstruction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {k d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear ((k + 2) * d) F) (rootsOfUnity n F))
  (κ : ∀ i : Fin (BlockShape.uniform (k + 2) d hd).length,
    CentralTwoCocycle (GeneralLinear ((BlockShape.uniform (k + 2) d hd).size i) F)
      (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform (k + 2) d hd) κ H c) σ
    (MonoidHom.id _) ((BlockShape.uniform (k + 2) d hd).leviEmbedding F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "B" => BlockShape.uniform (k + 2) d hd
local notation "I" => BlockShape.leviRootSubsetEquiv ((k + 2) * d) B
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A scalar in a single block is the block scalar of the corresponding single tuple. -/
private theorem leviEmbedding_scalar_eq_blockScalar' {r : ℕ} (C : BlockShape r) (p : Fin C.length)
    (a : Fˣ) :
    C.leviEmbedding F (leviBlockInclusion C p (scalar a)) = C.blockScalar F (Pi.mulSingle p a) := by
  simp only [BlockShape.blockScalar, MonoidHom.comp_apply]
  apply congrArg (C.leviEmbedding F)
  funext q
  change (Pi.mulSingle p (scalar a) : C.Levi F) q = scalar ((Pi.mulSingle p a : Fin C.length → Fˣ) q)
  by_cases hq : q = p
  · subst hq
    simp
  · simp [Pi.mulSingle_eq_of_ne hq]

/-- The product of the central block scalars `(ϖ ^ (k + 1 - i)) ^ n` over all blocks `i` of the
uniform covered Levi, a central element of the covered Levi. If `n ≠ 0`, its block-scalar
projection has strictly increasing valuations (`strictMono_valuation_kpUniformDominantScalar`). -/
def kpUniformDominantScalar : Subgroup.center (leviPreimage B σ) :=
  ∏ i : Fin (k + 2), ⟨coveredLeviBlockScalarPower B σ κ H c mB n i ((ϖ) ^ (k + 1 - i.val)),
    coveredLeviBlockScalarPower_mem_center B σ κ H c mB n rootsOfUnity_pow_self i _⟩

theorem projection_kpUniformDominantScalar :
    projection σ (kpUniformDominantScalar hd σ κ H c mB).val.val =
      (B).blockScalar F (fun i => ((ϖ) ^ (k + 1 - i.val)) ^ n) := by
  classical
  let φ : Subgroup.center (leviPreimage B σ) →* GeneralLinear ((k + 2) * d) F :=
    (projection σ).comp ((leviPreimage B σ).subtype.comp (Subgroup.center _).subtype)
  have hfac : ∀ i : Fin (k + 2),
      φ ⟨coveredLeviBlockScalarPower B σ κ H c mB n i ((ϖ) ^ (k + 1 - i.val)),
        coveredLeviBlockScalarPower_mem_center B σ κ H c mB n rootsOfUnity_pow_self i _⟩ =
      (B).blockScalar F (Pi.mulSingle (i : Fin (B).length) (((ϖ) ^ (k + 1 - i.val)) ^ n)) :=
    fun i => (projection_coveredLeviBlockScalarPower B σ κ H c mB n i _).trans
      (leviEmbedding_scalar_eq_blockScalar' B i _)
  have hS : ∀ S : Finset (Fin (k + 2)),
      φ (∏ i ∈ S, (⟨coveredLeviBlockScalarPower B σ κ H c mB n i ((ϖ) ^ (k + 1 - i.val)),
        coveredLeviBlockScalarPower_mem_center B σ κ H c mB n rootsOfUnity_pow_self i _⟩ :
          Subgroup.center (leviPreimage B σ))) =
      (B).blockScalar F (∏ i ∈ S,
        Pi.mulSingle (i : Fin (B).length) (((ϖ) ^ (k + 1 - i.val)) ^ n)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, map_one]
    | insert p S hp ih => simp only [Finset.prod_insert hp, map_mul, ih, hfac]
  change φ (∏ i : Fin (k + 2), _) = _
  rw [hS Finset.univ]
  congr 1
  exact Finset.univ_prod_mulSingle (fun i : Fin (k + 2) => ((ϖ) ^ (k + 1 - i.val)) ^ n)

/-- The uniformizer of the local field has valuation below one. -/
private theorem valuation_uniformizerUnit_lt_one :
    ValuativeRel.valuation F (((ϖ : Fˣ)) : F) < 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have hπ : e (ValuativeRel.valuation F (((ϖ : Fˣ)) : F)) = WithZero.exp (-1) :=
    (LocalFieldData.ofInstances F).discreteValuation_uniformizer
  rw [← e.strictMono.lt_iff_lt, hπ, map_one, WithZero.exp_lt_one_iff]
  norm_num

theorem strictMono_valuation_kpUniformDominantScalar (hn0 : n ≠ 0) :
    StrictMono (fun i : Fin (B).length =>
      ValuativeRel.valuation F ((((ϖ) ^ (k + 1 - i.val)) ^ n : Fˣ) : F)) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hj : j.val < k + 2 := j.isLt
  have hϖ := valuation_uniformizerUnit_lt_one (F := F)
  simp only [Units.val_pow_eq_pow_val, map_pow, ← pow_mul]
  apply pow_lt_pow_right_of_lt_one₀ ?_ hϖ
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn0
    exact Nat.mul_lt_mul_of_pos_right (by omega) hn'
  · exact (ValuativeRel.valuation F).pos_iff.mpr (Units.ne_zero _)

variable {hd σ κ H c mB D hn}

/-- A nonzero subrepresentation of the induction of `A` has a nonzero Jacquet module along the
uniform covered Levi by first adjunction. -/
theorem nontrivial_kpLeviJacquet_of_injective
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    {Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)}
    [Nontrivial Y]
    (ι : letI := D.topology; Y ⟶ (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A)
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι)) :
    letI := D.topology
    Nontrivial ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj Y) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let hI : I ⊆ Finset.univ := Finset.subset_univ I
  let IndF := kpLeviInduction.{u, u} σ D hn hI
  let : IndF.PreservesZeroMorphisms :=
    RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners IndF
      (kpLeviInduction_mapsShortExactIntertwiners σ D hn hI
        ((kpLeviParabolicGeometry F ((k + 2) * d) n σ D hn).2.2.1 I Finset.univ hI))
  let adj := kpLeviFirstAdjunction σ D hn hI
  have h0 : adj.homEquiv Y A 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have hf : (adj.homEquiv Y A).symm ι = 0 := by
    apply SmoothRep.hom_ext'
    ext y
    rw [Subsingleton.elim y 0, map_zero]
    rfl
  have hι0 : ι = 0 := by
    calc ι = adj.homEquiv Y A ((adj.homEquiv Y A).symm ι) := ((adj.homEquiv Y A).apply_symm_apply ι).symm
      _ = 0 := by rw [hf, h0]
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  apply hy
  apply hι
  rw [hι0, map_zero]
  rfl

set_option maxHeartbeats 1000000 in
/-- **Annihilating polynomials from Jacquet profiles.** Let `τ` be an irreducible genuine
representation of the uniform covered Levi with `k + 2` blocks whose transport `A` to the covered
standard Levi is cuspidal with regular central character, and on which the `n`-th power of the lifted
uniformizer in block `i` acts by `zf i`. Let `π` be a nonzero genuine representation whose transport
`Y` to the covered Levi of the full root set embeds in the induction of `A`. Then there are a lift
`w` of the block reversal, a central element `g` of the covered Levi with an opposite Iwahori
contraction basis, an element `z` of the covered Levi and polynomials `p ≠ 0` and `p'` such that the
normalized Jacquet module of `π` along `B` is nonzero, `p` annihilates `z` on it, `p'` annihilates
the reversed element on the normalized Jacquet module along `B.reverse`, every root of `p` has the
norm `‖zf (e last)‖` of the last label of a profile `e` of `Y`, and every root of `p'` has the norm
`‖zf (q 0)‖` of the first label of a profile `q` of `Y`. -/
theorem exists_kpUniformProfileJacquetPolynomials
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hA : letI := D.topology; IsKPStandardCuspidal σ D hn I
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ.obj))
    (hτirr : letI := D.topology; τ.obj.IsIrreducible)
    (zf : Fin (k + 2) → ℂ)
    (hzτ : letI := D.topology; ∀ (i : Fin (k + 2)) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower B σ κ H c mB n i (ϖ)) v = zf i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (π : KPGenuineSmoothRep.{u, u} σ D.topology ε) [Nontrivial π.obj]
    (ι : letI := D.topology
      SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj ⟶
        (kpLeviInduction σ D hn (Finset.subset_univ I)).obj
          (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
            τ.obj))
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι)) :
    letI := D.topology
    ∃ (w : σ.Extension) (hw : projection σ w = (B).reverseMatrix F) (g : σ.Extension)
      (z : leviPreimage B σ) (p p' : ℂ[X]),
      (∀ x ∈ leviPreimage B σ, x * g = g * x) ∧
      Jacquet.HasOppositeIwahoriContractionBasis (kpParabolicTriple σ D hn B).U
        (leviPreimage B σ) (kpOppositeParabolicTriple σ D hn B).U g ∧
      Nontrivial ((kpNormalizedJacquet σ D hn ε B).obj π).obj ∧ p ≠ 0 ∧
      aeval (((kpNormalizedJacquet σ D hn ε B).obj π).obj.representation z) p = 0 ∧
      aeval (((kpNormalizedJacquet σ D hn ε (B).reverse).obj π).obj.representation
        (kpReverseLeviEquiv σ B w hw D z)) p' = 0 ∧
      (∀ x, p.IsRoot x → ∃ e : Equiv.Perm (Fin (k + 2)), HasKPUniformProfile hd σ D hn
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ.obj)
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj) e ∧
        ‖x‖ = ‖zf (e (Fin.last (k + 1)))‖) ∧
      (∀ x, p'.IsRoot x → ∃ q : Equiv.Perm (Fin (k + 2)), HasKPUniformProfile hd σ D hn
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ.obj)
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj) q ∧
        ‖x‖ = ‖zf (q 0)‖) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  classical
  have hU := kpRootShape_leviRootSubsetEquiv ((k + 2) * d) B
  let E1 := kpShapeLeviEquiv σ D I hU
  let A := SmoothRep.pullback E1 τ.obj
  let Y := SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  have hτnt := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hτirr
  -- the reversing lift and the contracting central element
  obtain ⟨w, hw⟩ := projection_surjective σ ((B).reverseMatrix F)
  let g := kpUniformDominantScalar hd σ κ H c mB
  have hbasis := kpHasOppositeIwahoriContractionBasis_of_pos (by positivity) σ D hn B g _
    (strictMono_valuation_kpUniformDominantScalar hd hn0)
    (projection_kpUniformDominantScalar hd σ κ H c mB)
  have hcomm : ∀ x ∈ leviPreimage B σ, x * g.val.val = g.val.val * x := fun x hx =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp g.property ⟨x, hx⟩)
  -- the Jacquet module along the uniform shape
  let XJ := ((kpNormalizedJacquet σ D hn ε B).obj π).obj
  let L := (kpLeviJacquet σ D hn (Finset.subset_univ I)).obj Y
  let h1 : SmoothRep.pullback E1 XJ ≅ L := kpNormalizedJacquetShapeIso σ D hn ε I hU π
  have hYnt : Nontrivial Y := (inferInstance : Nontrivial π.obj)
  have hLnt : Nontrivial L := nontrivial_kpLeviJacquet_of_injective A ι hι
  have hXnt : Nontrivial XJ := by
    have : Nontrivial (SmoothRep.pullback E1 XJ) :=
      (kpHom_injective_of_iso h1.symm).nontrivial
    exact this
  have htransfer : ∀ (t : Subgroup.center (kpStandardLevi σ I)) (p : ℂ[X]),
      aeval (L.representation (t : kpStandardLevi σ I)) p = 0 →
      aeval (XJ.representation (E1 (t : kpStandardLevi σ I))) p = 0 := by
    intro t p hp
    exact Langlands.ModuleEnd.aeval_eq_zero_of_injective_intertwine
      (SmoothRep.hom h1.hom).toLinearMap (kpHom_injective_of_iso h1)
      ((SmoothRep.pullback E1 XJ).representation (t : kpStandardLevi σ I))
      (L.representation (t : kpStandardLevi σ I))
      (fun v => by
        have hint := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom h1.hom)
          (t : kpStandardLevi σ I) v
        exact hint) p hp
  -- the last block scalar
  let t := kpUniformBlockScalarCenter hd σ κ H c mB (Fin.last (k + 1)) (ϖ)
  let z : leviPreimage B σ := coveredLeviBlockScalarPower B σ κ H c mB n (Fin.last (k + 1)) (ϖ)
  have hzt : E1 (t : kpStandardLevi σ I) = z := Subtype.ext (kpShapeLeviEquiv_val σ D I hU _)
  let P := Finset.univ.filter fun e : Equiv.Perm (Fin (k + 2)) =>
    HasKPUniformProfile hd σ D hn A Y e
  let p : ℂ[X] := ∏ e ∈ P, (X - C (kpUniformProfileScalar hd σ χ e t))
  have hp0 : p ≠ 0 := (monic_prod_of_monic _ _ fun e _ => monic_X_sub_C _).ne_zero
  have hpX : aeval (XJ.representation z) p = 0 := by
    rw [← hzt]
    apply htransfer
    apply aeval_kpUniformJacquet_eq_zero_of_profiles A hA χ hχ hreg ι hι t p
    intro e he
    simp only [p, Polynomial.IsRoot, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩) (sub_self _)
  have hlast : ∀ x, p.IsRoot x → ∃ e : Equiv.Perm (Fin (k + 2)),
      HasKPUniformProfile hd σ D hn A Y e ∧ ‖x‖ = ‖zf (e (Fin.last (k + 1)))‖ := by
    intro c' hc
    simp only [p, Polynomial.IsRoot, eval_prod, eval_sub, eval_X, eval_C] at hc
    obtain ⟨e, he, hce⟩ := Finset.prod_eq_zero_iff.mp hc
    refine ⟨e, (Finset.mem_filter.mp he).2, ?_⟩
    rw [sub_eq_zero.mp hce, norm_kpUniformProfileScalar_of_projection_eq_prod hd σ κ H c mB D hn0
      τ.obj hτnt (ϖ) zf hzτ χ hχ e {Fin.last (k + 1)} t
      (by rw [kpUniformBlockScalarProduct, Finset.prod_singleton]), Finset.prod_singleton]
  -- the first block scalar, after reversal
  let eR := kpReverseLeviEquiv σ B w hw D
  let z' := eR z
  have hz'mem : (z' : σ.Extension) ∈ kpStandardLevi σ I := by
    rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
    exact z'.property
  have hz'central : (⟨(z' : σ.Extension), hz'mem⟩ : kpStandardLevi σ I) ∈
      Subgroup.center (kpStandardLevi σ I) := by
    have hmem : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I → x ∈ leviPreimage (B).reverse σ := by
      intro x hx
      rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv] at hx
      exact hx
    refine Subgroup.mem_center_iff.mpr fun y => Subtype.ext ?_
    have hy : (y : σ.Extension) ∈ leviPreimage (B).reverse σ := hmem _ y.property
    obtain ⟨x, hx⟩ := eR.surjective ⟨y, hy⟩
    have hzc := Subgroup.mem_center_iff.mp (coveredLeviBlockScalarPower_mem_center B σ κ H c mB n
      rootsOfUnity_pow_self (Fin.last (k + 1)) (ϖ)) x
    have hmul := congrArg (fun q => ((eR q : leviPreimage (B).reverse σ) : σ.Extension)) hzc
    simp only [map_mul, hx] at hmul
    exact hmul
  let t' : Subgroup.center (kpStandardLevi σ I) := ⟨⟨z', hz'mem⟩, hz'central⟩
  have hzb : coveredLeviBlockProjection B σ z =
      leviBlockInclusion B (Fin.last (k + 1)) (scalar ((ϖ) ^ n)) := by
    apply (B).leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection]
    exact projection_coveredLeviBlockScalarPower B σ κ H c mB n _ _
  have hproj' : projection σ ((t' : kpStandardLevi σ I) : σ.Extension) =
      projection σ (((kpUniformBlockScalarProduct hd σ κ H c mB {(0 : Fin (k + 2))} (ϖ) :
        Subgroup.center (kpStandardLevi σ I)) : kpStandardLevi σ I) : σ.Extension) := by
    have h0 : projection σ (((kpUniformBlockScalarProduct hd σ κ H c mB {(0 : Fin (k + 2))} (ϖ) :
        Subgroup.center (kpStandardLevi σ I)) : kpStandardLevi σ I) : σ.Extension) =
        (B).leviEmbedding F (leviBlockInclusion B (0 : Fin (k + 2)) (scalar ((ϖ) ^ n))) := by
      rw [kpUniformBlockScalarProduct, Finset.prod_singleton]
      exact projection_coveredLeviBlockScalarPower B σ κ H c mB n _ _
    rw [h0]
    change projection σ (z' : σ.Extension) = _
    rw [← leviEmbedding_coveredLeviBlockProjection (B).reverse σ z',
      coveredLeviBlockProjection_kpReverseLeviEquiv, hzb]
    change (B).leviEmbedding F (leviReverseEquiv B
        (leviBlockInclusion B (Fin.last (k + 1)) (scalar ((ϖ) ^ n)))) =
      (B).leviEmbedding F (leviBlockInclusion B (0 : Fin (k + 2)) (scalar ((ϖ) ^ n)))
    congr 1
    funext i
    change (Pi.mulSingle (Fin.last (k + 1)) (scalar ((ϖ) ^ n)) : (B).Levi F) i.rev =
      (Pi.mulSingle (0 : Fin (k + 2)) (scalar ((ϖ) ^ n)) : (B).Levi F) i
    exact mulSingle_last_rev (m := k + 1) (G := GeneralLinear d F) (scalar ((ϖ) ^ n)) i
  let p' : ℂ[X] := ∏ e ∈ P, (X - C (kpUniformProfileScalar hd σ χ e t'))
  have hpY : aeval (((kpNormalizedJacquet σ D hn ε (B).reverse).obj π).obj.representation z') p' =
      0 := by
    have hzt' : E1 (t' : kpStandardLevi σ I) = z' :=
      Subtype.ext (kpShapeLeviEquiv_val σ D I hU _)
    change aeval (XJ.representation z') p' = 0
    rw [← hzt']
    apply htransfer
    apply aeval_kpUniformJacquet_eq_zero_of_profiles A hA χ hχ hreg ι hι t' p'
    intro e he
    simp only [p', Polynomial.IsRoot, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩) (sub_self _)
  have hfirst : ∀ x, p'.IsRoot x → ∃ q : Equiv.Perm (Fin (k + 2)),
      HasKPUniformProfile hd σ D hn A Y q ∧ ‖x‖ = ‖zf (q 0)‖ := by
    intro c' hc
    simp only [p', Polynomial.IsRoot, eval_prod, eval_sub, eval_X, eval_C] at hc
    obtain ⟨e, he, hce⟩ := Finset.prod_eq_zero_iff.mp hc
    refine ⟨e, (Finset.mem_filter.mp he).2, ?_⟩
    rw [sub_eq_zero.mp hce, norm_kpUniformProfileScalar_of_projection_eq_prod hd σ κ H c mB D hn0
      τ.obj hτnt (ϖ) zf hzτ χ hχ e {(0 : Fin (k + 2))} t' hproj', Finset.prod_singleton]
  exact ⟨w, hw, g.val.val, z, p, p', hcomm, hbasis, hXnt, hp0, hpX, hpY, hlast, hfirst⟩

/-- **The opposite Jacquet obstruction from profile norms.** In the setting of
`exists_kpUniformProfileJacquetPolynomials`, let `π` be admissible, and suppose that for any two
Jacquet profiles `e` and `q` of `Y`, `‖zf (e last)‖⁻¹ < ‖zf (q 0)‖`. Then `π` is not
unitarizable. -/
theorem kp_not_isUnitarizable_of_uniformProfileNorms
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hA : letI := D.topology; IsKPStandardCuspidal σ D hn I
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ.obj))
    (hτirr : letI := D.topology; τ.obj.IsIrreducible)
    (zf : Fin (k + 2) → ℂ)
    (hzτ : letI := D.topology; ∀ (i : Fin (k + 2)) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower B σ κ H c mB n i (ϖ)) v = zf i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (π : KPGenuineSmoothRep.{u, u} σ D.topology ε) [Nontrivial π.obj]
    (ι : letI := D.topology
      SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj ⟶
        (kpLeviInduction σ D hn (Finset.subset_univ I)).obj
          (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
            τ.obj))
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι))
    (hπadm : letI := D.topology; π.obj.IsAdmissible)
    (hineq : letI := D.topology; ∀ e q : Equiv.Perm (Fin (k + 2)),
      HasKPUniformProfile hd σ D hn
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ.obj)
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj) e →
      HasKPUniformProfile hd σ D hn
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ.obj)
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj) q →
      ‖zf (e (Fin.last (k + 1)))‖⁻¹ < ‖zf (q 0)‖) :
    letI := D.topology
    ¬ IsUnitarizable π.obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨w, hw, g, z, p, p', hcomm, hbasis, hXnt, hp0, hpX, hpY, hlast, hfirst⟩ :=
    exists_kpUniformProfileJacquetPolynomials (ε := ε) τ hA hτirr zf hzτ χ hχ hreg π ι hι
  refine kp_not_isUnitarizable_of_jacquetPolynomials σ D hn ε B w hw g π hcomm hbasis hπadm hXnt
    z p p' hp0 hpX hpY ?_
  intro x x' hx hx'
  obtain ⟨e, he, hxe⟩ := hlast x hx
  obtain ⟨q, hq, hxq⟩ := hfirst x' hx'
  rw [hxe, hxq]
  exact hineq e q he hq

/-- **The opposite Jacquet obstruction for comparison-shuffle profiles.** Let `k` be a positive
integer, `k < a < k + 1` and `0 < b < 1`. Let `τ` be an irreducible genuine representation of the
uniform covered Levi with `k + 2` blocks, on which the `n`-th power of the
lifted uniformizer in block `i` acts by a scalar of norm `b ^ (x_i - e)`, where
`x = [a, k, …, 1, 0]` is the comparison word and `e` its mean. Let its transport `A` to the
covered standard Levi be cuspidal with regular central character. If `π` is a nonzero admissible
genuine representation whose transport to the covered Levi of the full root set embeds in the
induction of `A` and all of whose Jacquet profiles are comparison shuffles, then `π` is not
unitarizable. -/
theorem kp_not_isUnitarizable_of_comparisonShuffleProfiles
    {a b : ℝ} (hk : 0 < k) (ha : (k : ℝ) < a) (ha' : a < (k : ℝ) + 1) (hb : 0 < b) (hb' : b < 1)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hA : letI := D.topology; IsKPStandardCuspidal σ D hn I
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ.obj))
    (hτirr : letI := D.topology; τ.obj.IsIrreducible)
    (zf : Fin (k + 2) → ℂ)
    (hzτ : letI := D.topology; ∀ (i : Fin (k + 2)) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower B σ κ H c mB n i (ϖ)) v = zf i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (π : KPGenuineSmoothRep.{u, u} σ D.topology ε) [Nontrivial π.obj]
    (ι : letI := D.topology
      SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj ⟶
        (kpLeviInduction σ D hn (Finset.subset_univ I)).obj
          (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
            τ.obj))
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι))
    (hπadm : letI := D.topology; π.obj.IsAdmissible)
    (hzn : ∀ i, ‖zf i‖ =
      reducibilityComparisonCenteredNorm k a b (reducibilityComparisonWord k a i))
    (hprof : letI := D.topology; ∀ e : Equiv.Perm (Fin (k + 2)),
      HasKPUniformProfile hd σ D hn
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ.obj)
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj) e →
      IsReducibilityComparisonShuffle e) :
    letI := D.topology
    ¬ IsUnitarizable π.obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨w, hw, g, z, p, p', hcomm, hbasis, hXnt, hp0, hpX, hpY, hlast, hfirst⟩ :=
    exists_kpUniformProfileJacquetPolynomials (ε := ε) τ hA hτirr zf hzτ χ hχ hreg π ι hι
  refine kp_not_isUnitarizable_of_comparisonJacquetPolynomials σ D hn ε B hk ha ha' hb hb' w hw
    g π hcomm hbasis hπadm hXnt z p p' hp0 hpX hpY ?_ ?_
  · intro x hx
    obtain ⟨e, he, hxe⟩ := hlast x hx
    exact ⟨e, hprof e he, hxe.trans (hzn _)⟩
  · intro x hx
    obtain ⟨q, -, hxq⟩ := hfirst x hx
    exact ⟨q, hxq.trans (hzn _)⟩

end Obstruction

end Langlands.KazhdanPatterson
